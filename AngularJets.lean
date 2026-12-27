import DensityJets

/-! Summability of the winding majorant and local bounds in pose coordinates. -/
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

def tail (m : ℕ) (n : ℤ) := (1+|(n:ℝ)|)^m * exp (-|(n:ℝ)|)

theorem tail_nn (m : ℕ) (n : ℤ) : 0 ≤ tail m n := by unfold tail; positivity

theorem tail_sum (m : ℕ) : Summable (tail m) := by
  have hs : Summable (fun n : ℤ => exp (-|(n:ℝ)|)) := by simpa using weighted_sum 0
  refine Summable.of_nonneg_of_le (tail_nn _) ?_ ((hs.add (weighted_sum m)).mul_left (2^m))
  intro n
  dsimp [tail]
  rw [← one_add_mul, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  rcases le_total |(n:ℝ)| 1 with h | h
  · exact (pow_le_pow_left₀ (by positivity) (by linarith : 1 + |(n:ℝ)| ≤ 2) m).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))
  · refine (pow_le_pow_left₀ (by positivity) (by linarith : 1 + |(n:ℝ)| ≤ 2*|(n:ℝ)|) m).trans ?_
    rw [mul_pow]; exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)

def angleCost (t a : ℝ) (x : Pose) := exp (((1+‖x‖+|a|)^2+(2*t)^2)/(2*t))

theorem theta_le (z : Pose) : |z.2.2| ≤ ‖z‖ :=
  by
    rw [Prod.norm_def,Prod.norm_def,Real.norm_eq_abs z.2.2]
    exact (le_max_right _ _).trans (le_max_right _ _)

theorem near {x z : Pose} (hz : z ∈ ball x 1) : ‖z‖ ≤ 1+‖x‖ := by
  rw [mem_ball,dist_eq_norm] at hz
  have e := norm_add_le (z-x) x
  rw [sub_add_cancel] at e
  exact e.trans (add_le_add hz.le le_rfl)

theorem inc_near {x z : Pose} (hz : z ∈ ball x 1) (a : ℝ) (n : ℤ) :
    |inc a n z - inc a n x| ≤ 1 := by
  rw [mem_ball,dist_eq_norm] at hz
  unfold inc winding
  rw [add_sub_add_right_eq_sub,sub_sub_sub_cancel_right]
  exact (theta_le (z-x)).trans hz.le

theorem gauss_near {t : ℝ} (ht : 0 < t) {x z : Pose} (hz : z ∈ ball x 1) (a : ℝ) (n : ℤ) :
    gauss t a n z ≤ angleCost t a x * exp (-|(n:ℝ)|) := by
  have hz' : |z.2.2-a| ≤ 1+‖x‖+|a| :=
    (abs_sub _ _).trans (add_le_add ((theta_le _).trans (near hz)) le_rfl)
  have hs := pow_le_pow_left₀ (abs_nonneg _) hz' 2
  rw [sq_abs] at hs
  unfold gauss angleCost inc winding
  rw [← exp_add, exp_le_exp,div_le_iff₀ (by positivity : 0 < 2*t),add_mul,div_mul_cancel₀ _ (by positivity)]
  have h : 1 ≤ π^2 := by nlinarith [Real.pi_gt_three]
  have h' := mul_le_mul_of_nonneg_left h (sq_nonneg (n:ℝ))
  nlinarith only [hs,h',sq_nonneg (2*(z.2.2-a)+n*π),sq_abs (n:ℝ),
    sq_nonneg (2*(2*t)-|(n:ℝ)|),sq_nonneg (n:ℝ)]

theorem radius_near {t a C : ℝ} {β : ℝ → ℝ} (hb : Valid t a β)
    {x z : Pose} (hz : z ∈ ball x 1) (ht : 0 < t) (hC : 0 ≤ C) (n : ℤ) (m : ℕ) :
    C * radius t a β n z ^ m * gauss t a n z ≤
      (C*(2+‖x‖)^m*angleCost t a x) * tail m n * ((cov t a β n z).det⁻¹)^m := by
  let d := (cov t a β n z).det⁻¹
  have hn : 0 ≤ d := zero_le_one.trans (hb.one n z)
  have hr : radius t a β n z ≤ (2+‖x‖)*(1+|(n:ℝ)|)*d :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith [near hz]) (by positivity)) hn
  have hc := pow_le_pow_left₀ (zero_le_one.trans (radius_ge hb n z).1) hr m
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hc hC) (gauss_near ht hz a n)
    (exp_pos _).le (by positivity)).trans
  unfold tail
  rw [mul_pow,mul_pow]
  exact le_of_eq (by unfold d; ring)

end Regularity

end Sew

end Lift
end Vision
end BridgeSpectrum

