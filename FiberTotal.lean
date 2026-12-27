import ScaleArea

/-! The two rescaled capped conductances integrate to the original cutoff with the exact normalization. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
namespace Trial
open Pair
open Sew Sew.Regularity
open scoped ENNReal

variable {K : Kernel Pose} (p : Parameters K) (hK : SmoothKernel K)
    (hvol : K.vol = (volume : Measure Pose).restrict fundamental) (δ : ℝ)

include hK

theorem cap_meas {a b : ℝ} (hab : a < b) (τ l r m n : ℝ) :
    Measurable (capped p τ a b l r m n) := by
  have hr : Measurable (fun q => resistance p q a b) := by
    have hw : Measurable (fun y : Point × ℝ => (p.density (pose y.1 y.2))⁻¹) :=
      ((p.weight hK).C1.continuous.measurable.comp (show Measurable
        (fun y : Point × ℝ => pose y.1 y.2) by unfold pose; fun_prop)).inv
    unfold resistance
    simp only [intervalIntegral.integral_of_le hab.le]
    exact hw.stronglyMeasurable.integral_prod_right'.measurable
  exact (hr.inv.min ((measurable_const.mul (slabMass_meas p hK l r)).min
      (measurable_const.mul (slabMass_meas p hK m n)))).indicator inside_meas

theorem weight_meas (i : Bool) : Measurable (flowWeight p i δ) := by
  cases i
  · exact cap_meas p hK zero_range _ _ _ _ _
  · exact cap_meas p hK half_range _ _ _ _ _

theorem scaled_meas (i : Bool) :
    Measurable (fun y => ENNReal.ofReal (scaledWeight p i y δ)) :=
  (measurable_const.mul ((weight_meas p hK δ i).comp
    (place_cont i p.T).measurable)).ennreal_ofReal

omit hK in
theorem cut_scale_pos : 0 < massUnit p.T * denom p * p.T :=
  mul_pos (mul_pos (unit_pos p.time) (denom_pos p)) p.time

theorem total_single (i : Bool) : (∫⁻ y, ENNReal.ofReal (scaledWeight p i y δ)) =
    ∫⁻ q, ENNReal.ofReal ((massUnit p.T * denom p * p.T) * flowWeight p i δ q) := by
  let F := fun q => ENNReal.ofReal ((massUnit p.T * denom p * p.T) * flowWeight p i δ q)
  have hf : Measurable F := (measurable_const.mul (weight_meas p hK δ i)).ennreal_ofReal
  refine Eq.trans ?_ (area_place i p.time hf)
  apply lintegral_congr
  intro y
  have hp := p.time
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold scaledWeight intensity
  ring

def rescaled (y : Point) :=
  ENNReal.ofReal (scaledWeight p false y δ) + ENNReal.ofReal (scaledWeight p true y δ)

theorem rescaled_meas : Measurable (rescaled p δ) :=
  (scaled_meas p hK δ false).add (scaled_meas p hK δ true)

include hvol in
theorem total_rescaled : (∫⁻ y, rescaled p δ y) =
    ENNReal.ofReal ((massUnit p.T * denom p * p.T) *
      cutoffMass p (allowance p δ slack)) := by
  have ht : 0 ≤ allowance p δ slack := by unfold allowance; positivity
  let S := fixedStrips p hK hvol ht
  let c := massUnit p.T * denom p * p.T
  have hn (q : Point) : 0 ≤ c * (S.w q + S.v q) :=
    mul_nonneg (cut_scale_pos p).le (add_nonneg (S.positive _).1 (S.positive _).2)
  unfold rescaled
  rw [lintegral_add_left (scaled_meas p hK δ false),total_single p hK,
    total_single p hK,← lintegral_add_left
      ((measurable_const.mul (weight_meas p hK δ false)).ennreal_ofReal)]
  change _ = ENNReal.ofReal (c * ∫ q, S.w q + S.v q)
  rw [← integral_const_mul,ofReal_integral_eq_lintegral_ofReal (S.mass.const_mul c)
    (Eventually.of_forall hn)]
  apply lintegral_congr
  intro q
  change ENNReal.ofReal (c*S.w q) + ENNReal.ofReal (c*S.v q) = _
  rw [mul_add,ENNReal.ofReal_add (mul_nonneg (cut_scale_pos p).le (S.positive q).1)
    (mul_nonneg (cut_scale_pos p).le (S.positive q).2)]

end Trial
end Lift
end Vision
end BridgeSpectrum
