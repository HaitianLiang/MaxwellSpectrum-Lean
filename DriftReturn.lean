import DriftReduce

/-! A reverse bound for radial differences. It also proves that the remaining contraction estimate is necessary for the stated well localization. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


def RadialControl (hn : 3 ≤ n) (T δ : ℝ) :=
  ∀ f, testClass f → driftRadial hn T f ≤ windAllowance hn T δ f

theorem drift_volume_cancel {T : ℝ} (ht : 0 < T) :
    driftVolume n T * ENNReal.ofReal (((driftScale T)^spatialDim n)⁻¹) = 1 := by
  have ha : 0 < driftScale T := by unfold driftScale; positivity
  rw [driftVolume,pow_mul,← ENNReal.ofReal_pow (half_pos ht).le,
    ← ENNReal.ofReal_pow (sq_nonneg _),← ENNReal.ofReal_mul (by positivity)]
  change ENNReal.ofReal (driftScale T ^ spatialDim n * (driftScale T ^ spatialDim n)⁻¹) = 1
  rw [mul_inv_cancel₀ (pow_ne_zero _ ha.ne'),ENNReal.ofReal_one]

theorem drift_return (hn : 3 ≤ n) {T r : ℝ} (ht : 0 < T) (hu : T/2 ≤ 1/2)
    (hr : 0 < r) (hs : r ≤ 1/4) {f : Full n → ℝ} (hf : testClass f) :
    driftVolume n T * driftRadial hn T f ≤ 4 * windResidual hn T r f := by
  obtain ⟨a,he⟩ := wind_optimal hn ht hr hs hf
  obtain ⟨ha,hb⟩ := driftScale_bounds ht hu
  let G (z : Full n) := ENNReal.ofReal ((f z - windFit r a z.1)^2)
  let A := shrinkPoint (n := n) (driftScale T)
  let μ := maxwellMeasure hn T
  have hG : Measurable G := (((full_test_meas hn hf).sub
    ((windFit_meas hn _ _).comp measurable_fst)).pow_const (2:ℕ)).ennreal_ofReal
  have hA : Measurable A := measurable_fst.prodMk (measurable_const.smul measurable_snd)
  have he' : windResidual hn T r f = ∫⁻ z, G z.val ∂μ := he
  have h₁ : driftVolume n T * (∫⁻ z, G z.val ∂μ) ≤ windResidual hn T r f := by
    rw [← he']
    exact mul_le_of_le_one_left' (driftVolume_le _ (by linarith))
  have h₂ : driftVolume n T * (∫⁻ z, G (A z.val) ∂μ) ≤ windResidual hn T r f := by
    have h := mul_le_mul_left' (dilation_law hn ht ha (by linarith) hG) (driftVolume n T)
    rw [← mul_assoc,drift_volume_cancel ht,one_mul] at h
    rw [he']
    refine le_trans (mul_le_mul_left' (lintegral_mono fun z => ?_) _) h
    apply le_mul_of_one_le_left'
    apply one_le_pow₀
    apply ENNReal.one_le_ofReal.mpr
    apply one_le_exp
    exact div_nonneg (mul_nonneg (by nlinarith) ((sq_nonneg _).trans (spatial_sq_bound hn _)))
      (by positivity)
  have hh : driftRadial hn T f ≤ ∫⁻ z, 2 * G z.val + 2 * G (A z.val) ∂μ := by
    refine lintegral_mono fun z => ?_
    have h := wind_triangle (f z.val) (windFit r a z.val.1) (f (A z.val))
    rw [sub_sq_comm (windFit _ _ _) (f (A _))] at h
    exact h
  have hm : Measurable (fun z : State n => G z.val) := hG.comp measurable_subtype_coe
  have hm' : Measurable (fun z : State n => G (A z.val)) :=
    (hG.comp hA).comp measurable_subtype_coe
  rw [lintegral_add_left (measurable_const.mul hm),lintegral_const_mul _ hm,lintegral_const_mul _ hm'] at hh
  refine (mul_le_mul_left' hh _).trans ?_
  rw [mul_add,mul_left_comm (driftVolume _ _) 2,mul_left_comm (driftVolume _ _) 2]
  exact (add_le_add (mul_le_mul_left' h₁ 2) (mul_le_mul_left' h₂ 2)).trans (le_of_eq (by ring))

theorem drift_cancel_le {V x y : ℝ≥0∞} (hV : 0 < V) (hf : V < ⊤)
    (h : V * x ≤ V * y) : x ≤ y := by
  simpa only [← mul_assoc,ENNReal.inv_mul_cancel hV.ne' hf.ne,one_mul] using mul_le_mul_left' h V⁻¹

theorem radial_from_local (hn : 3 ≤ n) {r δ : ℝ} (hr : 0 < r) (hs : r ≤ 1/4) (hd : 0 < δ)
    (h : ∀ᶠ T : ℝ in 𝓝[>] 0, Localizes hn T r δ) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, RadialControl hn T (δ/2) := by
  have hb := wind_absorb_both hn (show (4:ℝ≥0∞) < ⊤ by norm_num) (show (0:ℝ≥0∞) < 1 by simp)
    (by simp) (2*spatialDim n) (half_lt_self hd)
  simp only [one_mul] at hb
  filter_upwards [short_time_speed (n := n) (by norm_num : (0:ℝ) < 1/2),h,hb] with T hT hL hB
  obtain ⟨ht,hu,_⟩ := hT
  intro f hf
  have hp : 0 < driftVolume n T :=
    pos_iff_ne_zero.mpr (pow_ne_zero _ (ENNReal.ofReal_pos.mpr (half_pos ht)).ne')
  exact drift_cancel_le hp (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
    ((drift_return hn ht hu hr hs hf).trans
      ((mul_le_mul_left' ((wind_iff hn T r δ).mp hL f hf) _).trans (hB f)))

end Roots
end MaxwellNetwork
