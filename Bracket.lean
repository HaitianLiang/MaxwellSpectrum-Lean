import TailFlux
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Computing the commutator and a horizontal flux whose divergence is radial. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
open Pair.Rotating

namespace Radial

def Y (x : Pose) : Pose := (-sin x.2.2,cos x.2.2,0)
def ray (x : Pose) : Pose := (x.1,x.2.1,0)
def along (x : Pose) := x.1*cos x.2.2 + x.2.1*sin x.2.2
def across (x : Pose) := -x.1*sin x.2.2 + x.2.1*cos x.2.2

theorem c_direction (i : Fin 2) : ContDiff ℝ 2 (direction i) := by
  have ht : ContDiff ℝ 2 (fun x : Pose => x.2.2) := contDiff_snd.comp contDiff_snd
  fin_cases i
  · exact (Real.contDiff_cos.comp ht).prodMk ((Real.contDiff_sin.comp ht).prodMk contDiff_const)
  · exact contDiff_const

theorem c_along : ContDiff ℝ 2 along := by
  have ht : ContDiff ℝ 2 (fun x : Pose => x.2.2) := contDiff_snd.comp contDiff_snd
  exact (contDiff_fst.mul (Real.contDiff_cos.comp ht)).add
    ((contDiff_fst.comp contDiff_snd).mul (Real.contDiff_sin.comp ht))
theorem c_across : ContDiff ℝ 2 across := by
  have ht : ContDiff ℝ 2 (fun x : Pose => x.2.2) := contDiff_snd.comp contDiff_snd
  exact (contDiff_fst.neg.mul (Real.contDiff_sin.comp ht)).add
    ((contDiff_fst.comp contDiff_snd).mul (Real.contDiff_cos.comp ht))

theorem dtheta_dir (x : Pose) :
    fderiv ℝ (direction 0) x (direction 1 x) = Y x := by
  rcases x with ⟨a,b,t⟩
  have he := ((c_direction 0).differentiable (by norm_num) (a,b,t)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t a).prodMk ((hasDerivAt_const t b).prodMk (hasDerivAt_id' t)))
  exact he.unique ((Real.hasDerivAt_cos t).prodMk
    ((Real.hasDerivAt_sin t).prodMk (hasDerivAt_const t (0:ℝ))))

theorem bracket {f : Pose → ℝ} (hf : ContDiff ℝ 2 f) (x : Pose) :
    differentiate 1 (differentiate 0 f) x - differentiate 0 (differentiate 1 f) x =
      fderiv ℝ f x (Y x) := by
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiable le_rfl x
  have h (i j : Fin 2) : differentiate i (differentiate j f) x =
      fderiv ℝ f x (fderiv ℝ (direction j) x (direction i x)) +
        fderiv ℝ (fderiv ℝ f) x (direction i x) (direction j x) := by
    unfold differentiate
    rw [fderiv_clm_apply hd ((c_direction j).differentiable (by norm_num) x)]
    rfl
  have hv : fderiv ℝ (direction 1) x = 0 := fderiv_const_apply ((0,0,1) : Pose)
  have he := (hf.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  rw [h,h,dtheta_dir,hv,ContinuousLinearMap.zero_apply,map_zero,zero_add,he.eq,add_sub_cancel_right]

theorem radial_frame (x : Pose) :
    along x • direction 0 x + across x • Y x = ray x := by
  have h₁ := congrArg (fun r : ℝ => x.1*r) (sin_sq_add_cos_sq x.2.2)
  have h₂ := congrArg (fun r : ℝ => x.2.1*r) (sin_sq_add_cos_sq x.2.2)
  dsimp only at h₁ h₂
  ext <;> simp [along,across,ray,Y,direction] <;> linarith only [h₁,h₂]

theorem linear_derivatives (x : Pose) (v : Pose) (hv : v.2.2 = 0) :
    fderiv ℝ along x v = v.1*cos x.2.2 + v.2.1*sin x.2.2 ∧
    fderiv ℝ across x v = -v.1*sin x.2.2 + v.2.1*cos x.2.2 := by
  rcases x with ⟨a,b,t⟩
  rcases v with ⟨u,w,z⟩
  change z = 0 at hv; subst z
  have ha := ((hasDerivAt_id' (0:ℝ)).mul_const u).const_add a
  have hb := ((hasDerivAt_id' (0:ℝ)).mul_const w).const_add b
  have hc := ha.prodMk (hb.prodMk (hasDerivAt_const 0 t))
  have he := ((c_along.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt 0 hc).unique
    ((ha.mul_const (cos t)).add (hb.mul_const (sin t)))
  have he' := ((c_across.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt 0 hc).unique
    ((ha.neg.mul_const (sin t)).add (hb.mul_const (cos t)))
  simpa using And.intro he he'

theorem basic_derivatives (x : Pose) :
    differentiate 0 along x = 1 ∧ fderiv ℝ across x (Y x) = 1 ∧
    differentiate 0 across x = 0 ∧ differentiate 1 across x = -along x := by
  obtain ⟨h₁,h₂⟩ := linear_derivatives x (direction 0 x) rfl
  have h₃ := (linear_derivatives x (Y x) rfl).2
  refine ⟨?_,?_,?_,?_⟩
  · rw [differentiate,h₁]; simp [direction,← sq,cos_sq_add_sin_sq]
  · rw [h₃]; simp [Y,← sq,sin_sq_add_cos_sq]
  · rw [differentiate,h₂]; simp [direction]; ring
  · rcases x with ⟨a,b,t⟩
    have he := ((c_across.differentiable (by norm_num) (a,b,t))).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t a).prodMk ((hasDerivAt_const t b).prodMk (hasDerivAt_id' t)))
    have hz := he.unique (((Real.hasDerivAt_sin t).const_mul (-a)).add
      ((Real.hasDerivAt_cos t).const_mul b))
    change fderiv ℝ across (a,b,t) (0,0,1) = -(a*cos t + b*sin t)
    rw [hz]; ring

end Radial

end Lift
end Vision
end BridgeSpectrum

