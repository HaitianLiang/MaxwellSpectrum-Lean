import ReverseEstimate

/-! Keep both exponentials in a common majorant for the first two derivatives. -/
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

def kinetic (t a : ℝ) (β : ℝ → ℝ) (n : ℤ) (z : Pose) :=
  exp (-quadratic (dual (cov t a β n z)) z.1 z.2.1 / (2*t)) * gauss t a n z

theorem kinetic_pos (t a : ℝ) (β : ℝ → ℝ) (n : ℤ) (z : Pose) :
    0 < kinetic t a β n z := mul_pos (exp_pos _) (exp_pos _)

theorem kinetic_lower {t a : ℝ} (ht : 0 < t) {β : ℝ → ℝ} (hb : Valid t a β) (n : ℤ) (z : Pose) :
    baseFactor t * kinetic t a β n z ≤ density t a β n z := by
  have h : √(cov t a β n z).det ≤ 1 := by simpa using Real.sqrt_le_sqrt (hb.top n z)
  have hd := hb.det n z
  have ha : 1/(π*(2*t)) ≤ 1/(π*(2*t)*√(cov t a β n z).det) :=
    one_div_le_one_div_of_le (by positivity) (mul_le_of_le_one_right (by positivity) h)
  unfold baseFactor kinetic density
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (by positivity)) (exp_pos _).le)
    (exp_pos _).le

theorem kinetic_jet (t a : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ m : ℕ, ∀ β, Valid t a β → ∀ n z,
      Jet (density t a β n) z (C * radius t a β n z ^ m * kinetic t a β n z) := by
  have hg : Poly t a (fun _ n z => -(inc a n z)^2/(2*t)) :=
    (Poly.inc t a).sq.neg.mul (Poly.const t a (2*t)⁻¹)
  have hq : Poly t a (fun β n z => -quadratic (dual (cov t a β n z)) z.1 z.2.1 / (2*t)) :=
    (quad_poly t a).neg.mul (Poly.const t a (2*t)⁻¹)
  have hs : Poly t a (fun β n z => 1/(π*(2*t)*√(cov t a β n z).det)) := by
    simp only [one_div,mul_inv]
    simpa only [Real.sqrt_inv,mul_inv] using
      (Poly.const t a (π*(2*t))⁻¹).mul (sqrt_poly t a)
  obtain ⟨C,hC,m,h⟩ := ((Poly.const t a (√(π*(2*t)))⁻¹).mul hs).damped (hq.add hg)
  refine ⟨C,hC,m,fun β hb n z => ?_⟩
  have hj := h β hb n z
  simp only [exp_add,← mul_assoc] at hj
  unfold density kinetic gauss
  simp only [← mul_assoc]
  exact hj

def planeCost (t : ℝ) (m : ℕ) := (m.factorial:ℝ) * exp (1+π+t/2)

theorem plane_cost {t : ℝ} (ht : 0 < t) {z : Pose} (hz : |z.2.2| ≤ π) (m : ℕ) {q : ℝ}
    (hq : z.1^2+z.2.1^2 ≤ q) : (1+‖z‖)^m * exp (-q/(2*t)) ≤ planeCost t m := by
  have h : ‖z‖ ≤ π + (q/(2*t) + t/2) := by
    rw [Prod.norm_def,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,
      max_le_iff,max_le_iff]
    have h₁ (x : ℝ) (hx : x^2 ≤ q) : |x| ≤ q/(2*t) + t/2 := by
      rw [← sub_le_iff_le_add,le_div_iff₀ (by positivity)]
      linarith only [hx,sq_nonneg (|x|-t),sq_abs x]
    have ha := h₁ z.1 (by linarith [sq_nonneg z.2.1])
    have hb := h₁ z.2.1 (by linarith [sq_nonneg z.1])
    exact ⟨by linarith [pi_pos],by linarith [pi_pos],by linarith [abs_nonneg z.1]⟩
  have hf : 0 < (m.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hh := (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp (1+‖z‖) (by positivity) m)
  refine (mul_le_mul_of_nonneg_right hh (exp_pos _).le).trans ?_
  rw [planeCost,mul_comm (exp _), mul_assoc, ← exp_add]
  apply mul_le_mul_of_nonneg_left _ hf.le
  rw [exp_le_exp,neg_div]; linarith

def spaceCost (t a : ℝ) (m : ℕ) := planeCost t m * angleCost t a (0,0,π)

theorem space_nn (t a : ℝ) (m : ℕ) : 0 ≤ spaceCost t a m := by
  unfold spaceCost planeCost angleCost; positivity

theorem joint_cost {t a : ℝ} (ht : 0 < t) {β : ℝ → ℝ} (hb : Valid t a β)
    {z : Pose} (hz : |z.2.2| ≤ π) (n : ℤ) (m : ℕ) :
    radius t a β n z ^ m * kinetic t a β n z ≤
      spaceCost t a m * tail m n * ((cov t a β n z).det⁻¹)^m := by
  let x : Pose := (0,0,z.2.2)
  have hu := gauss_near ht (mem_ball_self (x := x) one_pos) a n
  have hh : ‖x‖ ≤ ‖((0,0,π):Pose)‖ := by
    simp [x,Prod.norm_def,Real.norm_eq_abs,abs_of_pos pi_pos,hz]
  have hv : angleCost t a x ≤ angleCost t a (0,0,π) := by
    unfold angleCost; gcongr
  have hw : gauss t a n z ≤ angleCost t a (0,0,π)*exp (-|(n:ℝ)|) :=
    hu.trans (mul_le_mul_of_nonneg_right hv (exp_pos _).le)
  have hp := plane_cost ht hz m (dual_lower (hb.2 (inc a n z)) (hb.trace n z) z.1 z.2.1)
  have hd := hb.det n z
  have h := mul_le_mul hp hw (exp_pos _).le (show 0 ≤ planeCost t m by unfold planeCost; positivity)
  have hc := mul_le_mul_of_nonneg_right h (show 0 ≤ (1+|(n:ℝ)|)^m * ((cov t a β n z).det⁻¹)^m
    by positivity)
  unfold kinetic radius spaceCost tail
  simp only [mul_pow]
  unfold cov at hc ⊢
  convert hc using 1 <;> ring

end Regularity
end Sew
end Lift
end Vision
end BridgeSpectrum
