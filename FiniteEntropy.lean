import EntropyFlow

/-! The half-time entropy is integrable under the explicit law. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
open Pair.Rotating

namespace Sew
open scoped ENNReal

namespace Regularity
open Metric

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (B : PinnedGaussian μ)
variable [IsProbabilityMeasure μ] {t : ℝ}

theorem entropy_integrable (hB : BridgeLaw B) (ht : 0 < t) (ht' : t ≤ 1) (d : ℝ) (z : Pose) :
    Integrable (fun y => legAt B t d (t/4) y * log (legAt B t d (t/4) y)) (flow B z (t/4)) := by
  haveI : IsProbabilityMeasure (flow B z (t/4)) := by
    constructor
    rw [flow,if_neg (by positivity : t/4 ≠ 0),withDensity_apply _ MeasurableSet.univ,
      setLIntegral_univ,transition_unit B (by positivity)]
  have hc : Continuous (legAt B t d (t/4)) :=
    (twice_of_bridge B hB _ (by linarith : 0 < t-2*(t/4)) d).continuous
  refine (integrable_const (1+(ceiling t)^2)).mono'
    (hc.measurable.mul (Real.measurable_log.comp hc.measurable)).aestronglyMeasurable ?_
  refine Eventually.of_forall fun y => ?_
  let v := legAt B t d (t/4) y
  have hp : 0 < v := positive_profile B hB (by linarith) d y
  have hu : v ≤ ceiling t := by
    unfold v legAt
    rw [show t-2*(t/4) = t/2 by ring]
    exact half_upper B hB ht ht' d y
  change ‖v * log v‖ ≤ _
  rw [Real.norm_eq_abs,abs_le]
  constructor
  · have hl := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.mpr hp)) hp.le
    rw [Real.log_inv,mul_sub,mul_inv_cancel₀ hp.ne'] at hl
    nlinarith [sq_nonneg (ceiling t)]
  · nlinarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hp) hp.le,
      pow_le_pow_left₀ hp.le hu 2]

end Regularity

end Sew

end Lift
end Vision
end BridgeSpectrum

