import PlanarTime

/-! Cross terms in the moving frame and their ordinary spatial increments. -/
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

def crossS (k : Pose → ℝ) (a b y : Pose) := S k y a * S k y b

variable {k : Pose → ℝ} {L : ℝ}

theorem Control.cross_diff (hk : Control k L) (a b : Pose) :
    Differentiable ℝ (crossS k a b) := (hk.S_diff a).mul (hk.S_diff b)

theorem Control.cross_grad (hk : Control k L) (a b z u : Pose) :
    fderiv ℝ (crossS k a b) z u =
    k z * (hessAt k z u a*scoreAt k z b + scoreAt k z a*hessAt k z u b +
      scoreAt k z u * scoreAt k z a * scoreAt k z b) := by
  have he := (ray_test (hk.cross_diff a b) z u).unique ((hk.S_ray z u a).mul (hk.S_ray z u b))
  simp only [zero_smul,add_zero,S] at he
  rw [he]
  linear_combination (hessAt k z u a*scoreAt k z b + scoreAt k z a*hessAt k z u b +
    scoreAt k z u * scoreAt k z a * scoreAt k z b)*Real.sq_sqrt (hk.pos z).le

theorem Control.cross_le (hk : Control k L) {a b : Pose} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (z : Pose) : |crossS k a b z| ≤ coef L^4 := by
  have aux (v : Pose) (hv : ‖v‖ ≤ 1) : |S k z v| ≤ coef L^2 :=
    (hk.S_bound _ _).trans (mul_le_of_le_one_right (sq_nonneg _) hv)
  rw [crossS,abs_mul]
  exact (mul_le_mul (aux a ha) (aux b hb) (abs_nonneg _) (sq_nonneg _)).trans_eq (by ring)

theorem Control.cross_bound (hk : Control k L) {a b : Pose} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (z : Pose) : ‖fderiv ℝ (crossS k a b) z‖ ≤ 6*coef L^4 := by
  have aux (v : Pose) (hv : ‖v‖ ≤ 1) : |S k z v| ≤ coef L^2 :=
    (hk.S_bound _ _).trans (mul_le_of_le_one_right (sq_nonneg _) hv)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  have aux' (v : Pose) (hv : ‖v‖ ≤ 1) :
      |√(k z)*(hessAt k z u v + scoreAt k z u*scoreAt k z v/2)| ≤ 3*coef L^2*‖u‖ :=
    (hk.S_ray_bound z u v).trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by positivity) hv) (norm_nonneg u))
  have he := (ray_test (hk.cross_diff a b) z u).unique ((hk.S_ray z u a).mul (hk.S_ray z u b))
  simp only [zero_smul,add_zero] at he
  rw [he,norm_eq_abs]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul (S k z a)]
  exact (add_le_add (mul_le_mul (aux' a ha) (aux b hb) (abs_nonneg _) (by positivity))
    (mul_le_mul (aux a ha) (aux' b hb) (abs_nonneg _) (sq_nonneg _))).trans_eq (by ring)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (A : Wiener μ)
def crossInc (k : Pose → ℝ) (h : ℝ) (z a b : Pose) (w : Ω × Point) :=
  (crossS k a b (draw A (2*h) z w) - crossS k a b z)/sigma h

theorem cross_inc_le (hk : Control k L) {h : ℝ} (hh : 0 < h) (z : Pose) {a b : Pose}
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    ∀ᵐ w ∂sampleLaw μ, |crossInc A k h z a b w| ≤ 6*coef L^4*envelope A w := by
  filter_upwards [increment_bound A (z := z) hh (hk.cross_diff a b) (hk.cross_bound ha hb)] with w hw
  rw [crossInc,abs_div,abs_of_pos (sigma_pos hh),div_le_iff₀ (sigma_pos hh)]
  exact hw.trans_eq (by ring)

end Regularity
end Sew
end Lift
end Vision
end BridgeSpectrum
