import FisherScore

/-! Normalised scores in Cartesian directions, including uniform estimates in the tails. -/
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

variable {k : Pose → ℝ} {L : ℝ}

theorem Control.r_diff (hk : Control k L) : Differentiable ℝ (rootK k) :=
  ((d₁ hk.smooth).sqrt fun y => (hk.pos y).ne').sqrt fun y => (sqrt_pos.mpr (hk.pos y)).ne'

theorem Control.S_diff (hk : Control k L) (v : Pose) :
    Differentiable ℝ (fun y => S k y v) :=
  ((d₁ hk.smooth).sqrt fun y => (hk.pos y).ne').mul
    ((d₂ (hk.smooth.log fun y => (hk.pos y).ne')).clm_apply (differentiable_const v))

theorem Control.S_cont (hk : Control k L) : Continuous (fun p : Pose × Pose => S k p.1 p.2) :=
  (hk.smooth.continuous.comp continuous_fst).sqrt.mul
    (((d₂ (hk.smooth.log fun y => (hk.pos y).ne')).continuous.comp continuous_fst).clm_apply continuous_snd)

theorem Control.r_grad (hk : Control k L) (z : Pose) :
    ‖fderiv ℝ (rootK k) z‖ ≤ coef L := by
  apply ContinuousLinearMap.opNorm_le_bound _ (coef_pos _).le
  intro u
  rw [(ray_test hk.r_diff z u).unique (hk.root_ray z u),norm_eq_abs,abs_div,abs_mul,
    abs_of_pos (hk.r_pos z),abs_of_pos (show (0:ℝ)<4 by norm_num)]
  have h := mul_le_mul_of_nonneg_left (hk.score_le z u) (hk.r_pos z).le
  nlinarith only [h,mul_le_mul_of_nonneg_right (hk.r_gain z) (norm_nonneg u),
    mul_nonneg (coef_pos L).le (norm_nonneg u)]

theorem Control.S_grad (hk : Control k L) (z v : Pose) :
    ‖fderiv ℝ (fun y => S k y v) z‖ ≤ 3*coef L^2*‖v‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  rw [(ray_test (hk.S_diff v) z u).unique (hk.S_ray z u v)]
  exact hk.S_ray_bound z u v

def refScore (k : Pose → ℝ) (h : ℝ) (z v : Pose) :=
  if sigma h < rootK k z then scoreAt k z v else 0

theorem Control.S_error (hk : Control k L) {h : ℝ} (hh : 0 < h) (z y v : Pose) (hv : ‖v‖ ≤ 1)
    {M : ℝ} (hm : 1 ≤ M) (hr : |rootK k y-rootK k z| ≤ coef L * (sigma h*M))
    (hs : |S k y v-S k z v| ≤ 3*coef L^2*‖v‖*(sigma h*M)) :
    |S k y v-refScore k h z v*√(k y)| ≤ 6*coef L^3*M^2*sigma h := by
  have hc := coef_pos L
  have hd := coef_one L
  have hm' := zero_lt_one.trans_le hm
  have hh' := sigma_pos hh
  have h₁ := hk.r_pos z
  have h₂ := hk.r_pos y
  have h₃ := mul_le_mul_of_nonneg_right (hk.r_gain z) (norm_nonneg v)
  have h₄ : |scoreAt k z v| *rootK k z ≤ coef L := by
    have e := mul_le_mul_of_nonneg_right (hk.score_le z v) h₁.le
    nlinarith only [e,h₃,mul_le_of_le_one_right hc.le hv]
  have d : coef L^2*(sigma h*M) ≤ coef L^3*M^2*sigma h := by
    have e := one_le_mul_of_one_le_of_one_le hd hm
    nlinarith only [mul_le_mul_of_nonneg_right e (by positivity : 0 ≤ coef L^2*sigma h*M)]
  unfold refScore
  split
  next hrz =>
    have he : rootK k y+rootK k z ≤ 3*coef L*M*rootK k z := by
      have h₀ := one_le_mul_of_one_le_of_one_le hd hm
      nlinarith only [hr,le_abs_self (rootK k y-rootK k z),
        mul_le_mul_of_nonneg_right h₀ h₁.le,
        mul_le_mul_of_nonneg_left hrz.le (by positivity : 0 ≤ coef L*M)]
    have hf := mul_le_mul_of_nonneg_left he (abs_nonneg (scoreAt k z v))
    have hb : |scoreAt k z v| *(rootK k y+rootK k z) ≤ 3*coef L^2*M := by
      nlinarith only [hf,mul_le_mul_of_nonneg_right h₄ (by positivity : 0 ≤ 3*coef L*M)]
    have hq := mul_le_mul hr hb (by positivity) (by positivity)
    have e : S k y v - scoreAt k z v*√(k y) =
        (S k y v-S k z v) - (rootK k y-rootK k z)*(scoreAt k z v*(rootK k y+rootK k z)) := by
      unfold S
      rw [← hk.r_sq,← hk.r_sq]; ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul (scoreAt k z v),abs_of_pos (add_pos h₂ h₁)]
    nlinarith only [hs,hq,d,mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ 3*coef L^2*sigma h*M)]
  next hrz =>
    rw [zero_mul,sub_zero]
    have e : rootK k y ≤ 2*coef L*sigma h*M := by
      nlinarith only [hr,le_abs_self (rootK k y-rootK k z),le_of_not_gt hrz,
        mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le hd hm) hh'.le]
    refine (hk.S_le y v).trans ?_
    nlinarith only [d,mul_le_mul_of_nonneg_left e hc.le,
      mul_le_of_le_one_right (mul_nonneg hc.le h₂.le) hv,show 0 ≤ coef L^2*sigma h*M by positivity]

end Regularity
end Sew
end Lift
end Vision
end BridgeSpectrum
