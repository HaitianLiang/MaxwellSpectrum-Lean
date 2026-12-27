import EntropyTime

/-! Derivatives in the initial pose of a coupled endpoint. Angular transport rotates the random displacement. -/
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

def J (v : Pose) : Pose := (-v.2.1,v.1,0)

theorem J_le (v : Pose) : ‖J v‖ ≤ ‖v‖ := by
  simp only [J,Prod.norm_def,norm_neg,norm_zero,max_eq_left (norm_nonneg _)]
  exact max_le ((le_max_left _ _).trans (le_max_right _ _)) (le_max_left _ _)

theorem angle_le (v : Pose) : |v.2.2| ≤ ‖v‖ :=
  (le_max_right ‖v.2.1‖ ‖v.2.2‖).trans (le_max_right _ _)

theorem ray_derivative (z v : Pose) (s : ℝ) : HasDerivAt (fun r : ℝ => z+r • v) v s := by
  simpa using ((hasDerivAt_id' s).smul_const v).const_add z

theorem ray_test {k : Pose → ℝ} (hk : Differentiable ℝ k) (z v : Pose) :
    HasDerivAt (fun r : ℝ => k (z+r • v)) (fderiv ℝ k z v) 0 := by
  simpa [Function.comp_def] using (hk _).hasFDerivAt.comp_hasDerivAt 0 (ray_derivative z v 0)

theorem ray_grad {k : Pose → ℝ} (hk : ContDiff ℝ 2 k) (z u v : Pose) :
    HasDerivAt (fun r : ℝ => fderiv ℝ k (z+r • u) v)
      (fderiv ℝ (fderiv ℝ k) z u v) 0 := by
  simpa [Function.comp_def] using (((d₂ hk _).hasFDerivAt.comp_hasDerivAt 0
    (ray_derivative z u 0)).clm_apply (hasDerivAt_const (0:ℝ) v))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (A : Wiener μ)

def push (t : ℝ) (z v : Pose) (w : Ω × Point) :=
  v + (√t*v.2.2) • J (speed A t z.2.2 w)
def bend (t : ℝ) (z u v : Pose) (w : Ω × Point) :=
  (√t*v.2.2*u.2.2) • J (J (speed A t z.2.2 w))

theorem speed_ray (t : ℝ) (z u : Pose) (w : Ω × Point) (s : ℝ) :
    HasDerivAt (fun r : ℝ => speed A t (z+r • u).2.2 w)
      (u.2.2 • J (speed A t (z+s • u).2.2 w)) s := by
  let q := hor A t w
  have he : HasDerivAt (fun r : ℝ => (z+r • u).2.2) u.2.2 s := by
    simpa using ((hasDerivAt_id' s).mul_const u.2.2).const_add z.2.2
  have h := ((he.cos.mul_const q.1).sub (he.sin.mul_const q.2)).prodMk
    (((he.sin.mul_const q.1).add (he.cos.mul_const q.2)).prodMk (hasDerivAt_const s (A.W w.1 1)))
  convert h using 1
  ext <;> simp [speed,J,pose,spin,q] <;> ring

theorem J_deriv {f : ℝ → Pose} {v : Pose} {s : ℝ} (hf : HasDerivAt f v s) (a : ℝ) :
    HasDerivAt (fun r => a • J (f r)) (a • J v) s := by
  have h₁ : HasDerivAt (fun r => (f r).1) v.1 s := xL.hasFDerivAt.comp_hasDerivAt s hf
  have h₂ : HasDerivAt (fun r => (f r).2.1) v.2.1 s := yL.hasFDerivAt.comp_hasDerivAt s hf
  exact HasDerivAt.const_smul a (h₂.neg.prodMk (h₁.prodMk (hasDerivAt_const s (0:ℝ))))

theorem draw_ray (t : ℝ) (z u : Pose) (w : Ω × Point) (s : ℝ) :
    HasDerivAt (fun r : ℝ => draw A t (z+r • u) w) (push A t (z+s • u) u w) s := by
  simpa only [draw,push,smul_smul] using
    (ray_derivative z u s).add ((speed_ray A t z u w s).const_smul (√t))

theorem push_ray (t : ℝ) (z u v : Pose) (w : Ω × Point) (s : ℝ) :
    HasDerivAt (fun r : ℝ => push A t (z+r • u) v w) (bend A t (z+s • u) u v w) s := by
  have h := (J_deriv (speed_ray A t z u w s) (√t*v.2.2)).const_add v
  convert h using 1
  ext <;> simp [bend,J] <;> ring

def pull (k : Pose → ℝ) (t : ℝ) (z v : Pose) (w : Ω × Point) :=
  fderiv ℝ k (draw A t z w) (push A t z v w)

def pullTwo (k : Pose → ℝ) (t : ℝ) (z u v : Pose) (w : Ω × Point) :=
  fderiv ℝ (fderiv ℝ k) (draw A t z w) (push A t z u w) (push A t z v w) +
    fderiv ℝ k (draw A t z w) (bend A t z u v w)

theorem pull_ray {k : Pose → ℝ} (hk : ContDiff ℝ 2 k)
    (t : ℝ) (z u v : Pose) (w : Ω × Point) (s : ℝ) :
    HasDerivAt (fun r : ℝ => pull A k t (z+r • u) v w) (pullTwo A k t (z+s • u) u v w) s :=
  ((d₂ hk _).hasFDerivAt.comp_hasDerivAt s (draw_ray A t z u w s)).clm_apply (push_ray A t z u v w s)

end Regularity
end Sew
end Lift
end Vision
end BridgeSpectrum
