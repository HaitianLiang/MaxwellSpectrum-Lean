import DriftCompact

/-! A uniform upper comparison of the spatial density with the exact angular marginal. Its cost is polynomial in time. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


def driftPeak (n : ℕ) := ENNReal.ofReal ((1/(4*π))^n) * (lossConst n)^2

theorem driftPeak_finite (hn : 3 ≤ n) : driftPeak n < ⊤ :=
  ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top (loss_finite hn))

theorem drift_point_cost (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t) (hv : speed n t ≤ 1)
    (y d : Coord n) (q : Space n) :
    ENNReal.ofReal t ^ (3*n) * (profile hn t 0 y q * profile hn t y d q) ≤
      driftPeak n * sliceWeight hn t y d := by
  let A := ENNReal.ofReal t ^ n
  have h := congrArg ENNReal.ofReal (peak_product n ht)
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow ht.le,
    ENNReal.ofReal_toReal (prefloor_finite n _).ne] at h
  have hx := mul_le_mul_left' (mul_le_mul' (profile_scaled hn ht hv 0 y q)
    (profile_scaled hn ht hv y d q)) A
  refine le_trans (le_of_eq ?_) (hx.trans (le_trans (le_of_eq ?_)
    (mul_le_mul_left' (slice_lower hn ht y d) (driftPeak n))))
  · rw [mul_comm 3 n,pow_mul,pow_succ,sq]
    unfold A
    ac_rfl
  · rw [driftPeak,← h,sq]
    unfold A prefloor
    ac_rfl

theorem drift_point (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t) (hv : speed n t ≤ 1)
    (y b : Coord n) (q : Space n) :
    ENNReal.ofReal t ^ (3*n) * (wrapped t b * posteriorWeight hn t b y q) ≤
      driftPeak n * angularSum hn t b y := by
  have he : wrapped t b * posteriorWeight hn t b y q =
      ∑' k, radial t (leg y b k) * (profile hn t 0 y q * profile hn t y (leg y b k) q) := by
    simp only [posteriorWeight,density,refold,zero_sub,profile_even,← ENNReal.tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [div_eq_mul_inv]
    have h := ENNReal.mul_inv_cancel (wrapped_range ht b).1.ne' (wrapped_range ht b).2.ne
    conv_rhs => rw [← one_mul (radial t _ * _),← h]
    ac_rfl
  rw [he,angularSum,← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun k => ?_
  rw [sliceTerm,mul_left_comm,mul_left_comm (driftPeak n)]
  exact mul_le_mul_left' (drift_point_cost hn ht hv _ _ _) _

end Roots
end MaxwellNetwork
