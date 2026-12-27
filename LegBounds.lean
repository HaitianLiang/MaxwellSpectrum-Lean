import GaussianRay
import Escape

/-! From estimates on individual heat kernels to the weighted horizontal tail. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
open Pair.Rotating

namespace Radial

variable {K : Kernel Pose} {H : ℝ}
def leg (K : Kernel Pose) (t d : ℝ) (x : Pose) := (K.p t (target d) x).toReal

theorem leg_pos {t : ℝ} (ht : 0 < t) (d : ℝ) (x : Pose) : 0 < leg K t d x :=
  ENNReal.toReal_pos (K.pos _ ht _ _) (K.finite _ ht _ _)

/-- Hypotheses on the individual heat kernels, at centered spatial endpoints. -/
structure LegBounds (K : Kernel Pose) (H : ℝ) : Prop where
  smooth : ∀ t, 0 < t → t ≤ 1 → ∀ d, ContDiff ℝ 2 (leg K t d)
  mixture : ∀ t, 0 < t → t ≤ 1 → ∀ d, Mixture t (leg K t d)
  gradient : ∀ t, 0 < t → t ≤ 1 → ∀ d x i, t*|differentiate i (leg K t d) x| ≤
    H * √(size x) * leg K t d x

theorem product_bounds {f g : Pose → ℝ} {c t : ℝ} (hc : 0 < c) (ht : 0 < t)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (fp : ∀ x, 0 < f x) (gp : ∀ x, 0 < g x)
    (fm : Mixture t f) (gm : Mixture t g)
    (fb : ∀ x i, t*|differentiate i f x| ≤ H * √(size x) * f x)
    (gb : ∀ x i, t*|differentiate i g x| ≤ H * √(size x) * g x)
    (x : Pose) :
    let w := fun x => c*(f x*g x)
    (∀ i, (2*t)*|differentiate i w x| ≤ 4*H*√(size x)*w x) ∧
    (2*t)*fderiv ℝ w x (ray x) ≤ -2*(size x-1)*w x := by
  let w := fun x => c*(f x*g x)
  have he (v : Pose) : fderiv ℝ w x v = c*(f x*fderiv ℝ g x v + g x*fderiv ℝ f x v) := by
    unfold w
    rw [fderiv_const_mul ((hf.mul hg).differentiable (by norm_num) x),
      fderiv_mul (hf.differentiable (by norm_num) x) (hg.differentiable (by norm_num) x)]
    rfl
  constructor
  · intro i
    change (2*t)*|fderiv ℝ w x (direction i x)| ≤ 4*H*√(size x)*(c*(f x*g x))
    rw [he,abs_mul,abs_of_pos hc]
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (abs_add_le _ _) hc.le) (by positivity : 0 ≤ 2*t)).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos (fp x),abs_of_pos (gp x)]
    have h1 := mul_le_mul_of_nonneg_left (fb x i) (mul_pos hc (gp x)).le
    have h2 := mul_le_mul_of_nonneg_left (gb x i) (mul_pos hc (fp x)).le
    unfold differentiate at h1 h2
    linarith only [h1,h2]
  · change 2*t*fderiv ℝ w x (ray x) ≤ -2*(size x-1)*(c*(f x*g x))
    rw [he]
    have h1 := mul_le_mul_of_nonneg_left (fm.radial ht (hf.of_le (by norm_num)) x)
      (mul_pos hc (gp x)).le
    have h2 := mul_le_mul_of_nonneg_left (gm.radial ht (hg.of_le (by norm_num)) x)
      (mul_pos hc (fp x)).le
    have h3 := mul_nonneg (sub_nonneg.mpr (size_ge x)) (mul_pos hc (mul_pos (fp x) (gp x))).le
    linarith only [h1,h2,h3]

theorem LegBounds.scores (h : LegBounds K H) (p : Parameters K) (ht : p.T ≤ 1) :
    Scores p (4*H) := by
  have h₀ := half_pos p.time
  have h₁ : p.T/2 ≤ 1 := by linarith
  have hp := ENNReal.toReal_pos (K.norm_pos p.time origin (target p.angle)) (K.norm_finite p.time _ _)
  have hs := h.smooth _ h₀ h₁
  have hm := h.mixture _ h₀ h₁
  have hg := h.gradient _ h₀ h₁
  have hb := product_bounds (inv_pos.mpr hp) h₀ (hs 0) (hs p.angle)
    (leg_pos h₀ _) (leg_pos h₀ _) (hm _) (hm _) (hg _) (hg _)
  simp only [show 2*(p.T/2) = p.T by ring] at hb
  exact ⟨contDiff_const.mul ((hs 0).mul (hs p.angle)),fun x => (hb x).1,fun x => (hb x).2⟩

end Radial

end Lift
end Vision
end BridgeSpectrum

