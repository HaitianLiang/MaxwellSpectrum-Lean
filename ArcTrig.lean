import ArcRatio

/-! Bounds for opposite angular changes of a squared projection. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


theorem ArcPair.mono {x y z e E : ℝ} (h : ArcPair x y z e) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hz : 0 ≤ z) (he : e ≤ E) :
    ArcPair x y z E :=
  ⟨h.left.trans (mul_le_mul_of_nonneg_right he (by positivity)),
   h.right.trans (mul_le_mul_of_nonneg_right he (by positivity)),h.upper.trans he,h.lower.trans he⟩

theorem arc_trig_side (x y a p : ℝ) :
    ((x*cos (a+p)+y*sin (a+p))^2-(x*cos a+y*sin a)^2)^2 ≤
      4*(x^2+y^2)*p^2*((x*cos a+y*sin a)^2+(x*cos (a+p)+y*sin (a+p))^2) := by
  let u := x*cos (a+p)+y*sin (a+p)
  let v := x*cos a+y*sin a
  have h₁ := sq_le_sq.mpr (pulse_cos (a+p) a)
  have h₂ := sq_le_sq.mpr (pulse_sin (a+p) a)
  rw [add_sub_cancel_left] at h₁ h₂
  have h₃ : (u-v)^2 ≤ 2*(x^2+y^2)*p^2 := by
    unfold u v
    linarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg x),
      mul_le_mul_of_nonneg_left h₂ (sq_nonneg y),
      sq_nonneg (x*(cos (a+p)-cos a)-y*(sin (a+p)-sin a))]
  change (u^2-v^2)^2 ≤ _*(v^2+u^2)
  rw [sq_sub_sq,mul_pow]
  linarith only [mul_le_mul_of_nonneg_left h₃ (sq_nonneg (u+v)),
    mul_nonneg (show 0 ≤ (x^2+y^2)*p^2 by positivity) (sq_nonneg (u-v))]

theorem arc_trig (x y a p : ℝ) :
    ArcPair ((x*cos a+y*sin a)^2) ((x*cos (a+p)+y*sin (a+p))^2)
      ((x*cos (a-p)+y*sin (a-p))^2) (4*(x^2+y^2)*p^2) := by
  refine ⟨arc_trig_side ..,by simpa only [sub_eq_add_neg,neg_sq] using arc_trig_side x y a (-p),?_,?_⟩
  all_goals
    let r := x*cos a+y*sin a
    let s := -x*sin a+y*cos a
    have h₁ : r^2+s^2 = x^2+y^2 := by
      unfold r s; linear_combination (x^2+y^2)*sin_sq_add_cos_sq a
    rw [show x*cos (a+p)+y*sin (a+p) = r*cos p+s*sin p by
          unfold r s; rw [cos_add,sin_add]; ring,
        show x*cos (a-p)+y*sin (a-p) = r*cos p-s*sin p by
          unfold r s; rw [cos_sub,sin_sub]; ring,← h₁]
    have h₂ := sq_le_sq.mpr (Real.abs_sin_le_abs (x := p))
    change _ ≤ 4*(r^2+s^2)*p^2
    generalize hr : x*cos a+y*sin a = w
    try rw [show w = r from hr.symm]
    linarith only [mul_le_mul_of_nonneg_left h₂ (sq_nonneg r),
      mul_le_mul_of_nonneg_left h₂ (sq_nonneg s),mul_nonneg (sq_nonneg r) (sq_nonneg (sin p)),
      mul_nonneg (sq_nonneg s) (sq_nonneg (sin p)),
      congrArg (fun t => r^2*t) (sin_sq_add_cos_sq p)]

end Roots
end MaxwellNetwork
