import WindSlice

/-! Unconditional physical localization up to one explicit spatial oscillation. The angular variables are identical in the two function evaluations of that term. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


open Metric

def windSpatial (hn : 3 ≤ n) (T : ℝ) (f : Full n → ℝ) :=
  ∫⁻ q in ball (0:Space n) (T/2), windDistance hn T f (windSlice f q)

def windVolume (n : ℕ) := volume (ball (0:Space n) 1)
def windE (n : ℕ) := windLocalA n * windPatchConst n * n
def windM (n : ℕ) := windLocalB n * windPatchConst n

theorem windE_fin (hn : 3 ≤ n) : windE n < ⊤ :=
  ENNReal.mul_lt_top (ENNReal.mul_lt_top (windLocalA_finite hn) (windPatchConst_finite hn)) (by simp)

theorem windM_fin (hn : 3 ≤ n) : windM n < ⊤ :=
  ENNReal.mul_lt_top (windLocalB_finite hn) (windPatchConst_finite hn)

theorem windVolume_pos (n : ℕ) : 0 < windVolume n :=
  isOpen_ball.measure_pos volume ⟨(0:Space n),mem_ball_self zero_lt_one⟩

theorem windSpatial_meas (hn : 3 ≤ n) {T : ℝ} (ht : 0 < T) {f : Full n → ℝ} (hf : testClass f) :
    Measurable (fun q => windDistance hn T f (windSlice f q)) := by
  haveI := maxwell_probability hn ht
  have hm := full_test_meas hn hf
  have h : Measurable (fun p : Space n × State n =>
      ENNReal.ofReal ((f p.2.val - f (p.2.val.1,p.1))^2)) :=
    (((hm.comp (measurable_subtype_coe.comp measurable_snd)).sub
      (hm.comp ((measurable_subtype_coe.fst.comp measurable_snd).prodMk measurable_fst))).pow_const
        (2:ℕ)).ennreal_ofReal
  exact h.lintegral_prod_right'

theorem windSpatial_energy_meas (hn : 3 ≤ n) {T : ℝ} (ht : 0 < T) {f : Full n → ℝ} (hf : testClass f) :
    Measurable (fun q => windEnergy hn T (windSlice f q)) := by
  haveI := maxwell_probability hn ht
  simp_rw [windSlice_energy_eq hn T hf]
  have h : Measurable (fun p : Space n × State n => windFees hn f (p.2.val.1,p.1)) :=
    (windFees_meas hn hf).comp ((measurable_subtype_coe.fst.comp measurable_snd).prodMk measurable_fst)
  exact h.lintegral_prod_right'

theorem windSpatial_norm_meas (hn : 3 ≤ n) {T : ℝ} (ht : 0 < T) {f : Full n → ℝ} (hf : testClass f) :
    Measurable (fun q => windNorm hn T (windSlice f q)) := by
  haveI := maxwell_probability hn ht
  have h : Measurable (fun p : Space n × State n => ENNReal.ofReal ((f (p.2.val.1,p.1))^2)) :=
    (((full_test_meas hn hf).comp
      ((measurable_subtype_coe.fst.comp measurable_snd).prodMk measurable_fst)).pow_const (2:ℕ)).ennreal_ofReal
  exact h.lintegral_prod_right'

theorem wind_spatial_reduction (hn : 3 ≤ n) {T r : ℝ} (ht : 0 < T) (hu : T/2 ≤ 1)
    (hv : speed n (T/2) ≤ 1) (hr : 0 < r) (hs : r ≤ 1/4) {f : Full n → ℝ} (hf : testClass f) :
    windVolume n * ENNReal.ofReal (T/2)^(n+spatialDim n) * windResidual hn T r f ≤
      2 * windSpatial hn T f + (windE n * ENNReal.ofReal (physicalEnergy hn T f) +
        windM n * windLeak T r * ENNReal.ofReal (secondMoment hn T f)) := by
  haveI : Nonempty (Fin n) := ⟨originIndex hn⟩
  have h := lintegral_mono (μ := volume.restrict (ball (0:Space n) (T/2)))
    (fun q => wind_approx hn ht hu hv hr hs hf (windSlice_smooth hf q))
  have hD := windSpatial_meas hn ht hf
  have hE := windSpatial_energy_meas hn ht hf
  have hM := windSpatial_norm_meas hn ht hf
  rw [lintegral_const,Measure.restrict_apply_univ,Measure.addHaar_ball volume _ (half_pos ht).le,
    ENNReal.ofReal_pow (half_pos ht).le,lintegral_add_left
    (measurable_const.mul (measurable_const.mul hD)),lintegral_const_mul _ (measurable_const.mul hD),
    lintegral_const_mul _ hD,lintegral_add_left (measurable_const.mul hE),
    lintegral_const_mul _ hE,lintegral_const_mul _ (measurable_const.mul hM),lintegral_const_mul _ hM] at h
  refine le_trans (le_of_eq ?_) (h.trans (add_le_add ?_ (add_le_add ?_ ?_)))
  · rw [windVolume,pow_add,windPower,spatialDim]
    ac_rfl
  · exact mul_le_of_le_one_left' (show windPower n T ≤ 1 from
      pow_le_one' (ENNReal.ofReal_le_one.mpr hu) _)
  · refine (mul_le_mul_left' (windSlice_energy hn ht hu hv hf) _).trans (le_of_eq ?_)
    unfold windE
    simp only [mul_assoc]
  · refine (mul_le_mul_left' (mul_le_mul_left' (windSlice_norm hn ht hu hv hf) _) _).trans (le_of_eq ?_)
    rw [windM,mul_left_comm (windLeak _ _) (windPatchConst _)]
    simp only [mul_assoc]

end Roots
end MaxwellNetwork
