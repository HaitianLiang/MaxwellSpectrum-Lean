import DriftCore

/-! A smaller comparison ball with explicit polynomial loss. Its radius may vary between the square of the half time and the half time. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Metric

def driftSmall (hn : 3 ≤ n) (T u : ℝ) (f : Full n → ℝ) :=
  ∫⁻ q in ball (0:Space n) u, windDistance hn T f (windSlice f q)

theorem driftSmall_eq (hn : 3 ≤ n) {T : ℝ} (ht : 0 < T) (u : ℝ) {f : Full n → ℝ}
    (hf : testClass f) :
    driftSmall hn T u f = ∫⁻ z, driftLocal f u z.val ∂maxwellMeasure hn T := by
  haveI := maxwell_probability hn ht
  have hm := full_test_meas hn hf
  have h : Measurable (fun p : Space n × State n =>
      ENNReal.ofReal ((f p.2.val - f (p.2.val.1,p.1))^2)) :=
    (((hm.comp (measurable_subtype_coe.comp measurable_snd)).sub
      (hm.comp ((measurable_subtype_coe.fst.comp measurable_snd).prodMk measurable_fst))).pow_const
        (2:ℕ)).ennreal_ofReal
  exact lintegral_lintegral_swap (f := fun q (z : State n) => driftSquare f z.val.1 z.val.2 q)
    h.aemeasurable

theorem drift_smaller (hn : 3 ≤ n) {T r u : ℝ} (ht : 0 < T) (hu : T/2 ≤ 1)
    (hv : speed n (T/2) ≤ 1) (hr : 0 < r) (hs : r ≤ 1/4) (hl : (T/2)^2 ≤ u) (hh : u ≤ T/2) {f : Full n → ℝ} (hf : testClass f) :
    windVolume n * ENNReal.ofReal (T/2)^(n+2*spatialDim n) * windResidual hn T r f ≤
      2 * driftSmall hn T u f + (windE n * ENNReal.ofReal (physicalEnergy hn T f) +
        windM n * windLeak T r * ENNReal.ofReal (secondMoment hn T f)) := by
  haveI : Nonempty (Fin n) := ⟨originIndex hn⟩
  have h := lintegral_mono (μ := volume.restrict (ball (0:Space n) u))
    (fun q => wind_approx hn ht hu hv hr hs hf (windSlice_smooth hf q))
  have hmono (G : Space n → ℝ≥0∞) : (∫⁻ q in ball 0 u, G q) ≤ ∫⁻ q in ball 0 (T/2), G q :=
    lintegral_mono' (Measure.restrict_mono (ball_subset_ball hh) le_rfl) le_rfl
  have hD := windSpatial_meas hn ht hf
  have hE := windSpatial_energy_meas hn ht hf
  have hM := windSpatial_norm_meas hn ht hf
  rw [lintegral_const,Measure.restrict_apply_univ,Measure.addHaar_ball volume _ ((sq_nonneg _).trans hl),
    ENNReal.ofReal_pow ((sq_nonneg _).trans hl),lintegral_add_left
    (measurable_const.mul (measurable_const.mul hD)),lintegral_const_mul _ (measurable_const.mul hD),
    lintegral_const_mul _ hD,lintegral_add_left (measurable_const.mul hE),
    lintegral_const_mul _ hE,lintegral_const_mul _ (measurable_const.mul hM),lintegral_const_mul _ hM] at h
  refine le_trans ?_ (h.trans (add_le_add ?_ (add_le_add ?_ ?_)))
  · have hs' := pow_le_pow_left' (ENNReal.ofReal_le_ofReal hl) (spatialDim n)
    rw [ENNReal.ofReal_pow (half_pos ht).le] at hs'
    rw [windVolume,pow_add,pow_mul,windPower]
    refine le_trans (mul_le_mul_right' (mul_le_mul_left' (mul_le_mul_left' hs' _) _) _) (le_of_eq ?_)
    unfold spatialDim
    ac_rfl
  · exact mul_le_of_le_one_left' (show windPower n T ≤ 1 from
      pow_le_one' (ENNReal.ofReal_le_one.mpr hu) _)
  · refine (mul_le_mul_left' ((hmono _).trans (windSlice_energy hn ht hu hv hf)) _).trans (le_of_eq ?_)
    unfold windE
    simp only [mul_assoc]
  · refine (mul_le_mul_left' (mul_le_mul_left' ((hmono _).trans (windSlice_norm hn ht hu hv hf)) _) _).trans (le_of_eq ?_)
    rw [windM,mul_left_comm (windLeak _ _) (windPatchConst _)]
    simp only [mul_assoc]

end Roots
end MaxwellNetwork
