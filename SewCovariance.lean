import SewPath

/-! Averaging the two covariances with the second path read backwards. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
open Pair.Rotating

namespace Sew
open scoped ENNReal

theorem sym_eq {A B : Sym} (a : A.a = B.a) (b : A.b = B.b) (d : A.d = B.d) : A=B := by
  cases A; cases B; simp_all

theorem cov_period (φ : ℝ → ℝ) (j : ℤ) :
    covariance (fun u => φ u+j*π) = covariance φ := by
  have h : ((-1:ℝ)^j)^2 = 1 := by
    rw [← sq_abs,← Real.norm_eq_abs,norm_zpow]; simp
  have he (x y : ℝ) : (-1:ℝ)^j*x*((-1:ℝ)^j*y) = x*y := by
    rw [mul_mul_mul_comm,← sq,h,one_mul]
  simp only [covariance,cos_add_int_mul_pi,sin_add_int_mul_pi,he,mul_pow,h,one_mul]

theorem split_integral {φ f g : ℝ → ℝ} (hc : Continuous φ)
    (h₁ : ∀ u ∈ Icc (0:ℝ) (1/2), φ u = f (2*u))
    (h₂ : ∀ u ∈ Icc (1/2:ℝ) 1, φ u = g (2-2*u)) :
    (∫ u in unitTime, φ u) = ((∫ u in unitTime, f u)+(∫ u in unitTime, g u))/2 := by
  have h₃ : (∫ u in (0:ℝ)..(1/2), φ u) = ∫ u in (0:ℝ)..(1/2), f (2*u) :=
    intervalIntegral.integral_congr (by rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/2)]; exact fun x h => h₁ x h)
  have h₄ : (∫ u in (1/2:ℝ)..1, φ u) = ∫ u in (1/2:ℝ)..1, g (2-2*u) :=
    intervalIntegral.integral_congr (by rw [uIcc_of_le (by norm_num : (1/2:ℝ) ≤ 1)]; exact fun x h => h₂ x h)
  simp only [unitTime,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 (1/2)) (hc.intervalIntegrable (1/2) 1),h₃,h₄,
    intervalIntegral.integral_comp_mul_left f (by norm_num : (2:ℝ) ≠ 0),
    intervalIntegral.integral_comp_sub_mul g (by norm_num : (2:ℝ) ≠ 0)]
  norm_num [smul_eq_mul]; ring

theorem split_covariance {φ f g : ℝ → ℝ} (hc : Continuous φ)
    (h₁ : ∀ u ∈ Icc (0:ℝ) (1/2), φ u = f (2*u))
    (h₂ : ∀ u ∈ Icc (1/2:ℝ) 1, φ u = g (2-2*u)) :
    covariance φ = midM (covariance f) (covariance g) := by
  have hi (F : ℝ → ℝ) (h : Continuous F) :
      (∫ u in unitTime, F (φ u)) = ((∫ u in unitTime, F (f u))+(∫ u in unitTime, F (g u)))/2 :=
    split_integral (f := fun t => F (f t)) (g := fun t => F (g t)) (h.comp hc)
      (fun t ht => congrArg F (h₁ t ht)) (fun t ht => congrArg F (h₂ t ht))
  exact sym_eq (hi (fun x => cos x^2) (by fun_prop)) (hi (fun x => sin x*cos x) (by fun_prop))
    (hi (fun x => sin x^2) (by fun_prop))

def center (T l v : ℝ) := l/2+√T*v
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (B : PinnedGaussian μ)

theorem glue_cov (T d : ℝ) (j : ℤ) (z : ℝ × Ω × Ω) (x : ℝ)
    (hx : x = center T (winding d j) z.1) :
    covariance (liftPath T (winding d j) (paste B z)) =
    midM (matrix (T/2) 0 x (B.path z.2.1))
      (matrix (T/2) d (x-winding d j) (B.path z.2.2)) := by
  have hs : √(T/2) = √T*√(1/2) := by
    rw [show T/2 = (1/2)*T by ring,sqrt_mul (by norm_num),mul_comm]
  unfold matrix
  rw [← cov_period (angle (T/2) d (x-winding d j) (B.path z.2.2)) j]
  apply split_covariance (lift_continuous (paste_continuous B z))
  · intro u hu
    rw [liftPath,paste,if_pos hu.2,angle,half,hx,center,hs]; ring
  · intro u hu
    rw [liftPath,paste_right B z hu.1,angle,half,hx,center,hs,winding]; ring

theorem glue_mid (T l : ℝ) (z : ℝ × Ω × Ω) :
    liftPath T l (paste B z) (1/2) = center T l z.1 := by
  rw [liftPath,paste_mid,center]; ring

end Sew

end Lift
end Vision
end BridgeSpectrum

