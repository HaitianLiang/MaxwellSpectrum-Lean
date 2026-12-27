import FisherIncrement

/-! An integrable bound for the transported, centred Fisher increment and its square. -/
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

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (A : Wiener μ)
    {k : Pose → ℝ} {L h : ℝ}

theorem S_linear (k : Pose → ℝ) (z u v : Pose) (c : ℝ) :
    S k z (u+c • v) = S k z u+c*S k z v := by
  simp only [S,scoreAt,map_add,map_smul,smul_eq_mul]
  ring

def carried (k : Pose → ℝ) (h : ℝ) (z v : Pose) (w : Ω × Point) :=
  S k (draw A (2*h) z w) (push A (2*h) z v w)

def residual (k : Pose → ℝ) (h : ℝ) (z v : Pose) (w : Ω × Point) :=
  (carried A k h z v w - refScore k h z v * √(k (draw A (2*h) z w)))/sigma h

def weighted (k : Pose → ℝ) (h : ℝ) (z v : Pose) (w : Ω × Point) :=
  √(k (draw A (2*h) z w)) * residual A k h z v w

theorem push_meas (t : ℝ) (z v : Pose) : Measurable (push A t z v) :=
  measurable_const.add (measurable_const.smul
    ((show Measurable J by unfold J; fun_prop).comp (speed_meas A t z.2.2)))

theorem carry_meas (hk : Control k L) (h : ℝ) (z v : Pose) :
    Measurable (carried A k h z v) := by
  have he := hk.S_cont.measurable.comp ((draw_meas A (2*h) z).prodMk (push_meas A (2*h) z v))
  simp only [Function.comp_def] at he
  exact he

theorem res_meas (hk : Control k L) (h : ℝ) (z v : Pose) :
    Measurable (residual A k h z v) :=
  ((carry_meas A hk h z v).sub (measurable_const.mul
    (hk.smooth.continuous.measurable.comp (draw_meas A (2*h) z)).sqrt)).div_const _

theorem weighted_meas (hk : Control k L) (h : ℝ) (z v : Pose) :
    Measurable (weighted A k h z v) :=
  (hk.smooth.continuous.measurable.comp (draw_meas A (2*h) z)).sqrt.mul (res_meas A hk h z v)

theorem residual_bound (hk : Control k L) (hh : 0 < h) (z v : Pose) (hv : ‖v‖ ≤ 1) :
    ∀ᵐ w ∂sampleLaw μ, ‖residual A k h z v w‖ ≤ 7*coef L^3*envelope A w^2 := by
  filter_upwards [speed_le A (mul_pos two_pos hh) z.2.2,
    increment_bound A (z := z) hh hk.r_diff hk.r_grad,
    increment_bound A (z := z) hh (hk.S_diff v) (fun x => hk.S_grad x v)] with w hw hr hs
  have h₁ := hk.S_error hh z _ v hv (env_one A w) hr hs
  let y := draw A (2*h) z w
  let V := speed A (2*h) z.2.2 w
  have hc := coef_pos L
  have H := sigma_pos hh
  have H' := zero_lt_one.trans_le (env_one A w)
  have he : |S k y (J V)| ≤ coef L^3*envelope A w^2 :=
    (hk.S_bound y (J V)).trans (mul_le_mul
      (pow_le_pow_right₀ (coef_one L) (by norm_num : 2 ≤ 3))
      (((J_le V).trans hw).trans (le_self_pow₀ (env_one A w) (by norm_num))) (norm_nonneg _) (by positivity))
  have h₂ : |sigma h*v.2.2*S k y (J V)| ≤ sigma h*(coef L^3*envelope A w^2) := by
    rw [abs_mul,abs_mul,abs_of_pos H]
    exact mul_le_mul (mul_le_of_le_one_right H.le ((angle_le v).trans hv)) he (abs_nonneg _) H.le
  unfold residual carried push
  rw [norm_eq_abs,abs_div,abs_of_pos H,div_le_iff₀ H,S_linear,add_sub_right_comm]
  exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

theorem weighted_bound (hk : Control k L) (hh : 0 < h) (z v : Pose) (hv : ‖v‖ ≤ 1) :
    ∀ᵐ w ∂sampleLaw μ, ‖weighted A k h z v w‖ ≤
      (coef L^2*(7*coef L^3))*envelope A w^2 := by
  filter_upwards [residual_bound A hk hh z v hv] with w hw
  unfold weighted
  rw [norm_mul,Real.norm_of_nonneg (sqrt_nonneg _),← hk.r_sq,mul_assoc]
  exact mul_le_mul (pow_le_pow_left₀ (hk.r_pos _).le (hk.r_le _) 2) hw (norm_nonneg _) (by positivity)

theorem res_sq_bound (hk : Control k L) (hh : 0 < h) (z v : Pose) (hv : ‖v‖ ≤ 1) :
    ∀ᵐ w ∂sampleLaw μ, ‖residual A k h z v w ^ 2‖ ≤
      (7*coef L^3)^2 * envelope A w^4 := by
  filter_upwards [residual_bound A hk hh z v hv] with w hw
  have he := pow_le_pow_left₀ (norm_nonneg _) hw 2
  rw [mul_pow,← pow_mul] at he
  rw [norm_pow]; exact he

end Regularity
end Sew
end Lift
end Vision
end BridgeSpectrum
