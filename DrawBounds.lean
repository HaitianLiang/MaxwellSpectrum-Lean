import FrozenMass

/-! A uniform lower bound for the favorable winding throughout the angular interval. -/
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

open Pair.Rotating

def penalty (R : ℝ) := 2*(π/3)*R+R^2

theorem speed_cost (i : Bool) {t v r R : ℝ} (ht : 0 < t) (hu : t ≤ 1)
    (hr : |r| ≤ R) (hv : |t*v| ≤ π/3) :
    t*(v^2+shortSpeed i r v^2) ≤ 2*(π/3)*|v| + penalty R := by
  have hR := (abs_nonneg r).trans hr
  have hh : |shortSpeed i r v| ≤ R+|v| := by
    cases i
    · exact (abs_sub (-r) v).trans (add_le_add_right (show |-r| ≤ R by rwa [abs_neg]) _)
    · exact (abs_sub _ _).trans (add_le_add_right hr _)
  have hs : shortSpeed i r v^2 ≤ (R+|v|)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hh _
  rw [abs_mul,abs_of_pos ht] at hv
  refine (mul_le_mul_of_nonneg_left (add_le_add_left hs _) ht.le).trans ?_
  rw [← sq_abs v,penalty]
  linarith only [mul_le_mul_of_nonneg_right hv (abs_nonneg v),
    mul_le_mul_of_nonneg_right hv hR,mul_le_mul_of_nonneg_right hu (sq_nonneg R)]

theorem breadth_lower {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) (v : ℝ) :
    1/(1+|v|) ≤ √t/breadth t v := by
  have hh : t ≤ √t := by nlinarith [sqrt_nonneg t,sq_sqrt ht.le]
  rw [div_le_div_iff₀ (by positivity) (breadth_pos ht v),
    one_mul,breadth,abs_mul,abs_of_pos ht,mul_add,mul_one]
  exact add_le_add_left (mul_le_mul_of_nonneg_right hh (abs_nonneg _)) _

theorem rate_low (v : ℝ) : 1 ≤ exp (π*|v|/8)*rate (v/8) := by
  have hp := cosh_pos (π*(v/8))
  rw [rate,← div_eq_mul_inv,le_div_iff₀ hp,one_mul,cosh_eq]
  have hh : |π*(v/8)| = π*|v|/8 := by rw [abs_mul,abs_of_pos pi_pos,abs_div,
    abs_of_pos (by norm_num : (0:ℝ)<8),mul_div_assoc]
  rw [← hh]
  linarith only [exp_le_exp.mpr (le_abs_self (π*(v/8))),
    exp_le_exp.mpr (neg_le_abs (π*(v/8)))]

theorem draw_bound (i : Bool) {t v r R : ℝ} (ht : 0 < t) (hu : t ≤ 1)
    (hr : |r| ≤ R) (hv : |t*v| ≤ π/3) :
    exp (π/8*|v|-penalty R) * (1/(1+|v|)) ≤
    rate (v/8)*(draw i true t r v + draw i false t r v) := by
  let j := decide (0 ≤ v)
  have hj : tiltExp j v = π*|v| := by
    by_cases hz : 0 ≤ v
    · simp [j,tiltExp,hz,abs_of_nonneg hz]
    · simp [j,tiltExp,hz,abs_of_neg (lt_of_not_ge hz)]
  have hboth : draw i j t r v ≤ draw i true t r v + draw i false t r v := by
    cases j
    · exact le_add_of_nonneg_left (draw_pos _ _ ht _ _).le
    · exact le_add_of_nonneg_right (draw_pos _ _ ht _ _).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hboth (rate_pos _).le)
  rw [draw_formula i j ht,hj,← mul_assoc]
  refine mul_le_mul ?_ (breadth_lower ht hu v) (by positivity) (by have := rate_pos (v/8); positivity)
  have he := mul_le_mul_of_nonneg_right (rate_low v)
    (exp_pos (π/8*|v|-penalty R)).le
  rw [one_mul,mul_comm (exp (π*|v|/8)),mul_assoc,← exp_add] at he
  refine he.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (rate_pos _).le)
  linarith only [speed_cost i ht hu hr hv,mul_nonneg pi_pos.le (abs_nonneg v)]

end Trial
end Lift
end Vision
end BridgeSpectrum
