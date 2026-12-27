import DriftSmall

/-! An integrated contraction bound with explicit exterior error for every nonnegative observable. The square of the half time brings the unit ball inside the steering ball. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


open Metric

def driftDiscount (T : ℝ) := ENNReal.ofReal (exp (-1/T))
def driftScale (T : ℝ) := (T/2)^2
def driftVolume (n : ℕ) (T : ℝ) := ENNReal.ofReal (T/2)^(2*spatialDim n)

theorem driftScale_bounds {T : ℝ} (ht : 0 < T) (hu : T/2 ≤ 1/2) :
    0 < driftScale T ∧ driftScale T ≤ 1/2 := by
  unfold driftScale
  exact ⟨by positivity,by nlinarith⟩

theorem driftShrink_dom (hn : 3 ≤ n) {T u : ℝ} (ht : 0 < T) (hu : T/2 ≤ 1/2)
    (hl : driftScale T ≤ u) (g : Full n → ℝ≥0∞) (z : Full n) :
    g (shrinkPoint (driftScale T) z) ≤ tiltSpace (T/2) (driftScale T) z.2 ^ 2 *
      ((driftRegion n u).indicator g (shrinkPoint (driftScale T) z) +
       driftDiscount T * g (shrinkPoint (driftScale T) z)) := by
  obtain ⟨ha,hb⟩ := driftScale_bounds ht hu
  have h₀ : 1/2 ≤ 1-(driftScale T)^2 := by nlinarith
  have hsq := spatial_sq_bound hn z.2
  by_cases hz : ‖z.2‖ < 1
  · have hm : shrinkPoint (driftScale T) z ∈ driftRegion n u := by
      change driftScale T • z.2 ∈ ball 0 u
      rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos ha]
      exact (mul_lt_of_lt_one_right ha hz).trans_le hl
    rw [Set.indicator_of_mem hm]
    refine le_trans le_self_add (le_mul_of_one_le_left' ?_)
    apply one_le_pow₀
    apply ENNReal.one_le_ofReal.mpr
    exact one_le_exp (div_nonneg (mul_nonneg (by linarith) ((sq_nonneg _).trans hsq)) (by positivity))
  refine le_trans ?_ (mul_le_mul_left' le_add_self _)
  rw [← mul_assoc]
  apply le_mul_of_one_le_left'
  rw [tiltSpace,driftDiscount,← ENNReal.ofReal_pow (exp_pos _).le,
    ← ENNReal.ofReal_mul (by positivity),sq,← exp_add,← exp_add,
    mul_div_cancel₀ T (by norm_num : (2:ℝ) ≠ 0),← add_div,← add_div]
  apply ENNReal.one_le_ofReal.mpr
  apply one_le_exp
  apply div_nonneg _ ht.le
  have h₁ : 1 ≤ spatialSq z.2 := by nlinarith [le_of_not_gt hz]
  nlinarith [mul_le_mul h₀ h₁ zero_le_one (show 0 ≤ 1-(driftScale T)^2 by linarith)]

theorem drift_shrink (hn : 3 ≤ n) {T u : ℝ} (ht : 0 < T) (hu : T/2 ≤ 1/2)
    (hl : driftScale T ≤ u) {g : Full n → ℝ≥0∞} (hg : Measurable g) :
    driftVolume n T *
      (∫⁻ z, g (shrinkPoint (driftScale T) z.val) ∂maxwellMeasure hn T) ≤
    driftInside hn T u g + driftDiscount T * (∫⁻ z, g z.val ∂maxwellMeasure hn T) := by
  obtain ⟨ha,hb⟩ := driftScale_bounds ht hu
  let a := driftScale T
  let G (z : Full n) := (driftRegion n u).indicator g z + driftDiscount T * g z
  have hi := hg.indicator (driftRegion_meas n u)
  have hm : Measurable G := hi.add (measurable_const.mul hg)
  have h := (lintegral_mono (μ := maxwellMeasure hn T) fun z =>
    driftShrink_dom hn ht hu hl g z.val).trans (dilation_law hn ht ha (by linarith) hm)
  have he : driftVolume n T * ENNReal.ofReal ((a^spatialDim n)⁻¹) = 1 := by
    rw [driftVolume,pow_mul,← ENNReal.ofReal_pow (half_pos ht).le,
      ← ENNReal.ofReal_pow (sq_nonneg _),← ENNReal.ofReal_mul (by positivity)]
    change ENNReal.ofReal (a^spatialDim n * (a^spatialDim n)⁻¹) = 1
    rw [mul_inv_cancel₀ (pow_ne_zero _ ha.ne'),ENNReal.ofReal_one]
  refine (mul_le_mul_left' h (driftVolume n T)).trans (le_of_eq ?_)
  rw [← mul_assoc,he,one_mul]
  have hj : Measurable (fun z : State n => (driftRegion n u).indicator g z.val) :=
    hi.comp measurable_subtype_coe
  have hk : Measurable (fun z : State n => g z.val) := hg.comp measurable_subtype_coe
  unfold G
  rw [lintegral_add_left hj,lintegral_const_mul _ hk]
  rfl

end Roots
end MaxwellNetwork
