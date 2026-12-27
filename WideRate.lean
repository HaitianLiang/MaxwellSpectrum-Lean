import CutoffLimit

/-! Integrable enlargement of the reciprocal cosh profile for controlling resistance tails. -/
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

def wide (η v : ℝ) := rate v + η * rate (v/8)

theorem wide_pos {η : ℝ} (he : 0 < η) (v : ℝ) : 0 < wide η v :=
  add_pos (rate_pos _) (mul_pos he (rate_pos _))

theorem wide_cont (η : ℝ) : Continuous (wide η) :=
  rate_smooth.continuous.add (continuous_const.mul
    (rate_smooth.continuous.comp (continuous_id.div_const _)))

theorem wide_mass (η : ℝ) : Integrable (wide η) ∧ (∫ v, wide η v) = 1+8*η := by
  have h : (∫ v : ℝ, rate (v/8)) = 8 := by
    rw [Measure.integral_comp_div rate,rate_mass,smul_eq_mul]
    norm_num
  have hi : Integrable (fun v => rate (v/8)) := by
    classical
    by_contra hn
    rw [integral_undef hn] at h
    norm_num at h
  refine ⟨rate_int.add (hi.const_mul η),?_⟩
  unfold wide
  rw [integral_add rate_int (hi.const_mul η),integral_const_mul,rate_mass,h,mul_comm]

theorem wide_range {η : ℝ} (he : 0 < η) (v : ℝ) :
    η ≤ exp (π*|v|/8)*wide η v ∧ exp (π*|v|/8)*wide η v ≤ 2*(1+η) := by
  have bounds (x : ℝ) (hx : 0 ≤ x) :
      1 ≤ exp (π*x)*rate x ∧ exp (π*x)*rate x ≤ 2 := by
    have hp := cosh_pos (π*x)
    have hn : exp (-(π*x)) ≤ exp (π*x) :=
      exp_le_exp.mpr (neg_le_self (mul_nonneg pi_pos.le hx))
    rw [rate,← div_eq_mul_inv,le_div_iff₀ hp,div_le_iff₀ hp,cosh_eq]
    constructor <;> linarith [exp_pos (-(π*x))]
  have ha (x : ℝ) : rate |x| = rate x := by
    rcases le_total x 0 with h|h
    · rw [abs_of_nonpos h,rate_neg]
    · rw [abs_of_nonneg h]
  have h₁ := (bounds |v| (abs_nonneg _)).2
  have h₂ := bounds |v/8| (abs_nonneg _)
  rw [ha] at h₁
  rw [ha,abs_div,abs_of_pos (by norm_num : (0:ℝ)<8),← mul_div_assoc] at h₂
  have h₃ : exp (π*|v|/8)*rate v ≤ 2 :=
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith [mul_nonneg pi_pos.le (abs_nonneg v)] : π*|v|/8 ≤ π*|v|)) (rate_pos v).le).trans h₁
  unfold wide
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h₂.1 he.le,
      mul_pos (exp_pos (π*|v|/8)) (rate_pos v)]
  · linarith only [mul_le_mul_of_nonneg_left h₂.2 he.le,h₃]

theorem wide_area {η T a b : ℝ} (he : 0 < η) (ht : 0 < T) (hab : a ≤ b) (d : ℝ) :
    (∫ x in a..b, wide η ((d-x)/T)) ≤ T*(1+8*η) := by
  have hh := wide_mass η
  have hi : Integrable (fun u => wide η (u/T)) := by
    classical
    by_contra hn
    have h := Measure.integral_comp_div (wide η) T
    rw [integral_undef hn,hh.2,smul_eq_mul,abs_of_pos ht] at h
    exact (by positivity : 0 < T*(1+8*η)).ne h
  rw [intervalIntegral.integral_comp_sub_left (fun u => wide η (u/T)) d,
    intervalIntegral.integral_of_le (sub_le_sub_left hab d)]
  refine (setIntegral_le_integral hi (Eventually.of_forall fun _ => (wide_pos he _).le)).trans_eq ?_
  rw [Measure.integral_comp_div (wide η),hh.2,smul_eq_mul,abs_of_pos ht]

end Trial
end Lift
end Vision
end BridgeSpectrum
