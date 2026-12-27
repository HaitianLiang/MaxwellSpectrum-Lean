import SplitNormal
import SplitPath

/-! Pathwise covariance of the joint bridge after the second segment is reversed. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
open Pair.Rotating
namespace Sew
open scoped ENNReal
namespace Cut
open Offset

variable (C : Ratio)

theorem split_integral {φ f g : ℝ → ℝ} (hc : Continuous φ)
    (h₁ : ∀ u ∈ Icc (0:ℝ) C.r, φ u = f (u/C.r))
    (h₂ : ∀ u ∈ Icc C.r 1, φ u = g ((1-u)/C.h)) :
    (∫ u in unitTime, φ u) = C.r*(∫ u in unitTime, f u)+C.h*(∫ u in unitTime, g u) := by
  have h₃ : (∫ u in (0:ℝ)..C.r, φ u) = ∫ u in (0:ℝ)..C.r, f (C.r⁻¹*u) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le C.rp.le]
    intro x hx
    rw [h₁ x hx,div_eq_inv_mul]
  have h₄ : (∫ u in C.r..1, φ u) = ∫ u in C.r..1, g (C.h⁻¹-C.h⁻¹*u) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (show C.r ≤ 1 by linarith [C.total,C.hp])]
    intro x hx
    rw [h₂ x hx,div_eq_inv_mul,mul_sub,mul_one]
  simp only [unitTime,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 C.r) (hc.intervalIntegrable C.r 1),h₃,h₄,
    intervalIntegral.integral_comp_mul_left f (inv_ne_zero C.rp.ne'),
    intervalIntegral.integral_comp_sub_mul g (inv_ne_zero C.hp.ne'),
    inv_inv,inv_inv,mul_zero,inv_mul_cancel₀ C.rp.ne',mul_one,sub_self,
    show C.h⁻¹-C.h⁻¹*C.r = 1 by
      rw [← mul_one C.h⁻¹, mul_assoc, one_mul,← mul_sub,show 1-C.r=C.h by linarith [C.total],
        inv_mul_cancel₀ C.hp.ne']]
  rfl

theorem split_covariance {φ f g : ℝ → ℝ} (hc : Continuous φ)
    (h₁ : ∀ u ∈ Icc (0:ℝ) C.r, φ u = f (u/C.r))
    (h₂ : ∀ u ∈ Icc C.r 1, φ u = g ((1-u)/C.h)) :
    covariance φ = mix C (covariance f) (covariance g) := by
  have hi (F : ℝ → ℝ) (h : Continuous F) :
      (∫ u in unitTime, F (φ u)) = C.r*(∫ u in unitTime, F (f u))+C.h*(∫ u in unitTime, F (g u)) :=
    split_integral C (f := fun t => F (f t)) (g := fun t => F (g t)) (h.comp hc)
      (fun t ht => congrArg F (h₁ t ht)) (fun t ht => congrArg F (h₂ t ht))
  exact sym_eq (hi (fun x => cos x^2) (by fun_prop)) (hi (fun x => sin x*cos x) (by fun_prop))
    (hi (fun x => sin x^2) (by fun_prop))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (B : PinnedGaussian μ)

theorem glue {T : ℝ} (ht : 0 < T) (a b : ℝ) (j : ℤ) (z : ℝ × Ω × Ω) (x : ℝ)
    (hx : x = center C T (winding (b-a) j) z.1) :
    matrix T a (winding (b-a) j) (paste C B z) =
    mix C (matrix (T*C.r) a x (B.path z.2.1))
      (matrix (T*C.h) b (x-winding (b-a) j) (B.path z.2.2)) := by
  have hr := C.rp
  have hh := C.hp
  unfold matrix
  rw [← cov_period (angle (T*C.h) b (x-winding (b-a) j) (B.path z.2.2)) j]
  have hc : Continuous (angle T a (winding (b-a) j) (paste C B z)) := by
    have := paste_continuous C B z
    unfold angle; fun_prop
  apply split_covariance C hc
  · intro u hu
    change angle T a _ (paste C B z) u = _
    rw [angle,paste_left C B z hu.2,angle,leg,hx,center,sqrt_mul ht.le,sqrt_mul ht.le]
    field_simp; ring
  · intro u hu
    change angle T a _ (paste C B z) u = _
    rw [angle,paste_right C B z hu.1,angle,leg,hx,center,sqrt_mul ht.le,sqrt_mul ht.le,winding]
    rw [show C.r = 1-C.h by linarith [C.total]]
    field_simp; ring

end Cut
end Sew
end Lift
end Vision
end BridgeSpectrum
