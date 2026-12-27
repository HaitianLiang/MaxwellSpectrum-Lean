import RadialFlux

/-! The radial multiplier for the centered visual model. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
open Pair.Rotating

namespace Radial

def size (x : Pose) := 1 + (x.1^2+x.2.1^2)
def outside := {x : Pose | 2 ≤ size x}

theorem c_size : ContDiff ℝ 2 size := by
  have hf : ContDiff ℝ 2 (fun x : Pose => x.1) := contDiff_fst
  have hy : ContDiff ℝ 2 (fun x : Pose => x.2.1) := contDiff_fst.comp contDiff_snd
  exact contDiff_const.add ((hf.pow 2).add (hy.pow 2))

theorem borel : MeasurableSet outside :=
  (isClosed_le continuous_const c_size.continuous).measurableSet

theorem size_ge (x : Pose) : 1 ≤ size x := le_add_of_nonneg_right (by positivity)
theorem size_pos (x : Pose) : 0 < size x := lt_of_lt_of_le one_pos (size_ge x)

theorem pair_sq (x : Pose) : along x^2 + across x^2 = size x-1 := by
  have h := congrArg (fun r : ℝ => (x.1^2+x.2.1^2)*r) (sin_sq_add_cos_sq x.2.2)
  unfold along across size
  dsimp only at h
  linarith only [h]

theorem projections (x : Pose) : |along x| ≤ √(size x) ∧ |across x| ≤ √(size x) := by
  have hp := size_pos x
  constructor <;> apply (sq_le_sq₀ (abs_nonneg _) (sqrt_nonneg _)).mp <;>
    rw [sq_abs,sq_sqrt hp.le] <;> linarith [pair_sq x,sq_nonneg (along x),sq_nonneg (across x)]

theorem size_diff (x v : Pose) :
    fderiv ℝ size x v = 2*(x.1*v.1+x.2.1*v.2.1) := by
  rcases x with ⟨x,y,t⟩; rcases v with ⟨u,v,w⟩
  have ha := ((hasDerivAt_id' (0:ℝ)).mul_const u).const_add x
  have hb := ((hasDerivAt_id' (0:ℝ)).mul_const v).const_add y
  have ht := ((hasDerivAt_id' (0:ℝ)).mul_const w).const_add t
  have hc := ha.prodMk (hb.prodMk ht)
  have h := ((c_size.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt 0 hc).unique
    (((ha.pow 2).add (hb.pow 2)).const_add 1)
  norm_num at h
  rw [h]; ring

theorem dir_size (x : Pose) (i : Fin 2) : |differentiate i size x| ≤ 2*√(size x) := by
  rw [differentiate,size_diff]
  fin_cases i
  · change |2*along x| ≤ _
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_left (projections x).1 (by norm_num)
  · change |2*(x.1*0+x.2.1*0)| ≤ _
    simp [Real.sqrt_nonneg]

variable {K : Kernel Pose} {p : Parameters K} {H : ℝ}
def scalar (p : Parameters K) (x : Pose) := p.T*p.density x / size x

theorem scalar_eq (x : Pose) : scalar p x * size x = p.T*p.density x :=
  div_mul_cancel₀ _ (size_pos x).ne'

theorem scalar_pos (x : Pose) : 0 < scalar p x :=
  div_pos (mul_pos p.time (p.density_pos x)) (size_pos x)

theorem scalar_bound (ht : p.T ≤ 1) (x : Pose) : scalar p x ≤ p.density x := by
  rw [scalar,div_le_iff₀ (size_pos x)]
  exact (mul_le_of_le_one_left (p.density_pos x).le ht).trans
    (le_mul_of_one_le_right (p.density_pos x).le (size_ge x))

theorem scalar_along (ht : p.T ≤ 1) (x : Pose) :
    |along x| * scalar p x ≤ p.density x := by
  have h : √(size x) ≤ size x := by
    apply (sq_le_sq₀ (sqrt_nonneg _) (size_pos x).le).mp
    rw [sq_sqrt (size_pos x).le]
    nlinarith [size_ge x]
  refine (mul_le_mul_of_nonneg_right ((projections x).1.trans h) (scalar_pos x).le).trans ?_
  rw [mul_comm,scalar_eq]
  exact mul_le_of_le_one_left (p.density_pos x).le ht

/-- Pointwise hypotheses on the weight. No integrated estimate is a field. -/
structure Scores (p : Parameters K) (H : ℝ) : Prop where
  smooth : ContDiff ℝ 2 p.density
  horizontal : ∀ x i, p.T*|differentiate i p.density x| ≤ H*√(size x)*p.density x
  radial : ∀ x, p.T * fderiv ℝ p.density x (ray x) ≤ -2*(size x-1)*p.density x

namespace Scores
variable (A : Scores p H)
include A

theorem regular : ContDiff ℝ 2 (scalar p) :=
  (contDiff_const.mul A.smooth).div c_size (fun x => (size_pos x).ne')

theorem differential (x v : Pose) :
    size x * fderiv ℝ (scalar p) x v =
    p.T * fderiv ℝ p.density x v - scalar p x * fderiv ℝ size x v := by
  have he : (fun z => scalar p z * size z) = (fun z => p.T*p.density z) := funext scalar_eq
  have he' := congrArg (fun f : Pose → ℝ => fderiv ℝ f x v) he
  dsimp only at he'
  rw [fderiv_mul (A.regular.differentiable (by norm_num) x) (c_size.differentiable (by norm_num) x),
    fderiv_const_mul (A.smooth.differentiable (by norm_num) x)] at he'
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul] at he'
  linarith only [he']

end Scores

end Radial

end Lift
end Vision
end BridgeSpectrum

