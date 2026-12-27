import CurvatureTime

/-! Weighted score estimates and directional calculus at the fourth-root scale. -/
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

def rootK (k : Pose → ℝ) (z : Pose) := √(√(k z))
def S (k : Pose → ℝ) (z v : Pose) := √(k z)*scoreAt k z v
def coef (L : ℝ) := 1+√(√L)

theorem coef_one (L : ℝ) : 1 ≤ coef L := le_add_of_nonneg_right (sqrt_nonneg _)
theorem coef_pos (L : ℝ) : 0 < coef L := zero_lt_one.trans_le (coef_one _)

variable {k : Pose → ℝ} {L : ℝ}

theorem Control.r_pos (hk : Control k L) (z : Pose) : 0 < rootK k z :=
  sqrt_pos.mpr (sqrt_pos.mpr (hk.pos z))

theorem Control.r_sq (hk : Control k L) (z : Pose) : rootK k z ^ 2 = √(k z) :=
  by have := hk.pos z; exact sq_sqrt (sqrt_nonneg _)

theorem Control.r_gain (hk : Control k L) (z : Pose) : rootK k z * gain k z ≤ coef L := by
  apply le_trans _ (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1))
  apply Real.le_sqrt_of_sq_le
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow,hk.r_sq,mul_pow,sq_sqrt (hk.pos z).le,← pow_mul]
  exact hk.bound z

theorem Control.r_le (hk : Control k L) (z : Pose) : rootK k z ≤ coef L :=
  (le_mul_of_one_le_right (hk.r_pos z).le (gain_spec hk.smooth (hk.pos z)).1).trans (hk.r_gain z)

theorem Control.score_le (hk : Control k L) (z v : Pose) : |scoreAt k z v| ≤ gain k z*‖v‖ := by
  have hp := hk.pos z
  rw [score_formula hk.smooth hp,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  exact (ContinuousLinearMap.le_of_opNorm_le _ (gain_spec hk.smooth hp).2.fst v).trans_eq (by ring)

theorem Control.S_le (hk : Control k L) (z v : Pose) :
    |S k z v| ≤ coef L * rootK k z * ‖v‖ := by
  rw [S,abs_mul,abs_of_nonneg (sqrt_nonneg _),← hk.r_sq]
  exact (mul_le_mul_of_nonneg_left (hk.score_le z v) (sq_nonneg _)).trans
    (by nlinarith only [mul_le_mul_of_nonneg_right (hk.r_gain z) (mul_nonneg (hk.r_pos z).le (norm_nonneg v))])

theorem Control.S_bound (hk : Control k L) (z v : Pose) :
    |S k z v| ≤ coef L^2*‖v‖ :=
  (hk.S_le z v).trans (mul_le_mul_of_nonneg_right (by
    rw [sq]; exact mul_le_mul_of_nonneg_left (hk.r_le z) (coef_pos _).le) (norm_nonneg _))

theorem Control.hess_le (hk : Control k L) (z u v : Pose) :
    |hessAt k z u v| ≤ 2*gain k z^2*‖u‖*‖v‖ :=
  ContinuousLinearMap.le_of_opNorm_le _
    (ContinuousLinearMap.le_of_opNorm_le _ (log_norms hk.smooth hk.pos z).2 u) v

theorem Control.root_ray (hk : Control k L) (z v : Pose) :
    HasDerivAt (fun r : ℝ => rootK k (z+r • v)) (rootK k z*scoreAt k z v/4) 0 := by
  have hp := hk.pos z
  have hh : 0 < k (z+(0:ℝ) • v) := hk.pos _
  have he := ((ray_test (d₁ hk.smooth) z v).sqrt hh.ne').sqrt (sqrt_pos.mpr hh).ne'
  simp only [zero_smul,add_zero] at he
  unfold rootK
  convert he using 1
  rw [score_formula hk.smooth hp]
  field_simp
  linear_combination 4 * (fderiv ℝ k z v) * √(k z) * Real.sq_sqrt (sqrt_nonneg (k z)) +
    4 * (fderiv ℝ k z v) * Real.sq_sqrt hp.le

theorem Control.S_ray (hk : Control k L) (z u v : Pose) :
    HasDerivAt (fun r : ℝ => S k (z+r • u) v)
      (√(k z)*(hessAt k z u v + scoreAt k z u*scoreAt k z v/2)) 0 := by
  have he := ray_grad (hk.smooth.log fun y => (hk.pos y).ne') z u v
  change HasDerivAt (fun r : ℝ => scoreAt k (z+r • u) v) (hessAt k z u v) 0 at he
  have h := ((hk.root_ray z u).pow 2).mul he
  have hs (x : Pose) : √(k x) = rootK k x ^ 2 := (hk.r_sq _).symm
  unfold S
  simp only [hs]
  convert h using 1
  simp; ring

theorem Control.S_ray_bound (hk : Control k L) (z u v : Pose) :
    |√(k z)*(hessAt k z u v + scoreAt k z u*scoreAt k z v/2)| ≤
    3*coef L^2*‖v‖*‖u‖ := by
  have hp := hk.r_pos z
  have hg := zero_le_one.trans (gain_spec hk.smooth (hk.pos z)).1
  have he := mul_le_mul (hk.score_le z u) (hk.score_le z v) (abs_nonneg _) (by positivity)
  rw [abs_mul,abs_of_nonneg (sqrt_nonneg _),← hk.r_sq]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (sq_nonneg _)).trans ?_
  rw [abs_div,abs_mul,abs_of_pos (two_pos : (0:ℝ)<2)]
  have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hp.le hg) (hk.r_gain z) 2)
    (mul_nonneg (norm_nonneg u) (norm_nonneg v))
  nlinarith only [hh,mul_le_mul_of_nonneg_left he (sq_nonneg (rootK k z)),
    mul_le_mul_of_nonneg_left (hk.hess_le z u v) (sq_nonneg (rootK k z)),
    show 0 ≤ rootK k z^2*gain k z^2*‖u‖*‖v‖ by positivity]

end Regularity
end Sew
end Lift
end Vision
end BridgeSpectrum
