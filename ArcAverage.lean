import ArcAffinity

/-! The affinity estimate survives marginalization. Constants and quadratic posterior marks need only a one-sided integral bound. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


theorem arc_average {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {x y z : Ω → ℝ≥0∞} (hy : Measurable y) (hz : Measurable z)
    {K : Ω → ℝ} {B : ℝ} (h : ∀ᵐ w ∂μ, ArcAff (x w) (y w) (z w) (K w))
    (hb : (∫⁻ w, ENNReal.ofReal (K w)*x w ∂μ) ≤ ENNReal.ofReal B * (∫⁻ w, x w ∂μ)) :
    ArcAff (∫⁻ w, x w ∂μ) (∫⁻ w, y w ∂μ) (∫⁻ w, z w ∂μ) B := by
  intro a b
  rw [ENNReal.ofReal_mul (show 0 ≤ 2*|a*b| by positivity),mul_assoc _ (ENNReal.ofReal B)]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_left' hb _))
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_const_mul _ hy,
    ← lintegral_const_mul _ hz,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_left (measurable_const.mul hy),
    ← lintegral_add_left ((measurable_const.mul hy).add (measurable_const.mul hz))]
  refine lintegral_mono_ae (h.mono fun w hw => ?_)
  rw [← mul_assoc _ (ENNReal.ofReal (K w)),← ENNReal.ofReal_mul (by positivity)]
  exact hw a b

def arcCost (n : ℕ) (t s R S : ℝ) := n*arcBill n t s R S+arcSpend n t s*R

theorem arcCost_nn (hn : 3 ≤ n) (t s : ℝ) {R : ℝ} (hr : 1 ≤ R) (S : ℝ) :
    0 ≤ arcCost n t s R S := by
  have h : 0 < R := by linarith
  have := arcSpend_nn hn t s
  unfold arcCost arcBill; positivity

def arcCeiling (n : ℕ) := arcConstant n * ((n:ℝ)+1+n*pulseCurvature n)
theorem arcCeiling_pos (hn : 3 ≤ n) : 0 < arcCeiling n := by
  have hh : 0 < arcConstant n := by linarith [arcConstant_ge hn]
  unfold arcCeiling pulseCurvature; positivity

theorem arc_posterior (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) (hs : speed n t ≤ 1)
    (s : ℝ) (y d : Coord n) (q : Space n) :
    (∫⁻ w, ENNReal.ofReal (arcCost n t s (pulseSize q) (pulseSum hn t y d w q)) *
      pinWeight hn t y d w q ∂batch n) ≤
    ENNReal.ofReal (arcCeiling n*s^2/t^6*pulseSize q)*profile hn t y d q := by
  let A := ((n:ℝ)+1)*arcSpend n t s*pulseSize q
  let B := (n:ℝ)*arcSpend n t s
  have hf := (pulseFraction_range hn q).1
  have hr : 0 < pulseSize q := by linarith [pulseSize_ge hn q]
  have hg := arcSpend_nn hn t s
  have ha : 0 ≤ A := by unfold A; positivity
  have hb : 0 ≤ B := by unfold B; positivity
  have he (S : ℝ) : arcCost n t s (pulseSize q) S = A+B*(pulseFraction q*(1+S)^2) := by
    unfold arcCost arcBill A B pulseFraction; ring
  have hw : Measurable (fun w => pinWeight hn t y d w q) :=
    weight_meas hn t y measurable_const measurable_id measurable_const
  simp_rw [he,ENNReal.ofReal_add ha (mul_nonneg hb (mul_nonneg hf.le (sq_nonneg _))),
    ENNReal.ofReal_mul hb,ENNReal.ofReal_mul hf.le,add_mul,mul_assoc]
  rw [lintegral_add_left (measurable_const.mul hw),lintegral_const_mul _ hw,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (add_le_add le_rfl (mul_le_mul_left' (pulse_posterior_scaled hn ht hu hs y d q) _)).trans ?_
  change ENNReal.ofReal A * profile hn t y d q + _ ≤ _
  rw [← mul_assoc,← add_mul,← ENNReal.ofReal_mul hb,← ENNReal.ofReal_add ha
    (show 0 ≤ B*(pulseCurvature n*pulseSize q/t^4) by unfold pulseCurvature; positivity)]
  apply mul_le_mul_right'
  apply ENNReal.ofReal_le_ofReal
  have hA := mul_le_of_le_one_right ha (pow_le_one₀ ht.le hu (n := 4))
  apply le_of_mul_le_mul_right _ (show 0 < t^4 by positivity)
  rw [add_mul,mul_assoc B,div_mul_cancel₀ _ (by positivity)]
  refine (add_le_add hA le_rfl).trans_eq ?_
  unfold A B arcSpend arcCeiling
  field_simp; ring

end Roots
end MaxwellNetwork
