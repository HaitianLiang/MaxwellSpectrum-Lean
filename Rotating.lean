import Measured
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! The rotating projective frame. Entries of the averaged covariance,
including its rank-one extension at zero displacement. -/
noncomputable section
open Real Filter MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Pair
namespace Rotating

def sinc := dslope Real.sin 0

theorem sinc_zero : sinc 0 = 1 := by rw [sinc,dslope_same,Real.deriv_sin,Real.cos_zero]

theorem sinc_eq {x : ℝ} (hx : x ≠ 0) : sinc x = sin x / x := by
  simp only [sinc,dslope_of_ne _ hx,slope_def_field,sin_zero,sub_zero]

@[fun_prop] theorem sinc_continuous : Continuous sinc := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases h : x = 0
  · subst x
    exact continuousAt_dslope_same.mpr Real.differentiableAt_sin
  · exact (continuousAt_dslope_of_ne h).mpr Real.continuous_sin.continuousAt

/-- The entries are xx, xy and yy of a real symmetric two-by-two matrix. -/
structure Sym where
  a : ℝ
  b : ℝ
  d : ℝ

def Sym.det (M : Sym) := M.a * M.d - M.b^2
def arc (θ l : ℝ) : Sym :=
  ⟨(1+sinc l*cos (2*θ+l))/2, sinc l*sin (2*θ+l)/2, (1-sinc l*cos (2*θ+l))/2⟩

theorem trig_diff (θ l : ℝ) :
    cos (θ+l) * sin (θ+l) - cos θ * sin θ = sin l * cos (2*θ+l) ∧
    sin (θ+l)^2 - sin θ^2 = sin l * sin (2*θ+l) := by
  have ha : (2*(θ+l)-2*θ)/2 = l := by ring
  have hb : (2*(θ+l)+2*θ)/2 = 2*θ+l := by ring
  have h1 := Real.sin_sub_sin (2*(θ+l)) (2*θ)
  have h2 := Real.cos_sub_cos (2*(θ+l)) (2*θ)
  rw [ha,hb,sin_two_mul,sin_two_mul] at h1
  rw [ha,hb,cos_two_mul,cos_two_mul] at h2
  constructor
  · linarith
  · rw [Real.sin_sq,Real.sin_sq]
    linarith

theorem arc_integrals (θ : ℝ) {l : ℝ} (hl : l ≠ 0) :
    (arc θ l).a = (∫ x in θ..θ+l, cos x ^ 2)/l ∧
    (arc θ l).b = (∫ x in θ..θ+l, sin x * cos x)/l ∧
    (arc θ l).d = (∫ x in θ..θ+l, sin x ^ 2)/l := by
  obtain ⟨h₁,h₂⟩ := trig_diff θ l
  simp only [arc,sinc_eq hl,integral_cos_sq,integral_sin_mul_cos₁,integral_sin_sq]
  constructor
  · field_simp
    rw [← h₁]
    ring
  constructor
  · field_simp
    rw [← h₂]
    ring
  · field_simp
    rw [← h₁]
    ring

theorem arc_zero (θ : ℝ) :
    (arc θ 0).a = cos θ ^ 2 ∧ (arc θ 0).b = sin θ*cos θ ∧ (arc θ 0).d = sin θ^2 := by
  simp only [arc,sinc_zero,add_zero,one_mul,sin_two_mul,cos_two_mul,Real.sin_sq]
  constructor
  · ring
  constructor <;> ring

theorem arc_det (θ l : ℝ) : (arc θ l).det = (1 - sinc l ^ 2)/4 := by
  simp only [Sym.det,arc,mul_pow,div_pow,Real.sin_sq]
  ring

theorem singular (θ : ℝ) : (arc θ 0).det = 0 ∧ (arc θ 0).a + (arc θ 0).d = 1 := by
  rw [arc_det,sinc_zero]
  simp only [arc]
  constructor <;> ring

theorem cut_det (θ : ℝ) :
    (arc θ (π/2)).det = prD ∧ (arc θ (-(π/2))).det = prD := by
  rw [arc_det,arc_det,sinc_eq (by positivity),sinc_eq (by have := pi_pos; linarith),
    sin_neg,sin_pi_div_two,prD]
  constructor <;> field_simp <;> ring

theorem cut_pair (θ : ℝ) :
    (arc θ (π/2)).a + (arc θ (-(π/2))).a = 1 ∧
    (arc θ (π/2)).b + (arc θ (-(π/2))).b = 0 ∧
    (arc θ (π/2)).d + (arc θ (-(π/2))).d = 1 := by
  have h : sinc (-(π/2)) = sinc (π/2) := by
    rw [sinc_eq (by have := pi_pos; linarith),sinc_eq (by positivity),sin_neg,neg_div_neg_eq]
  simp only [arc,h,cos_add,sin_add,sin_neg,cos_neg,cos_pi_div_two,sin_pi_div_two]
  constructor
  · ring
  constructor <;> ring

theorem prD_pos : 0 < prD := by
  have h : 4 < π^2 := by nlinarith [Real.pi_gt_three]
  exact sub_pos.mpr ((div_lt_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith))


/-- Full-time zero-displacement well density in dimension two. -/
def well (l : ℝ) := 1 / (2*π*Real.sqrt (arc 0 l).det)

theorem well_limit {ι : Type*} {l : Filter ι} {f : ι → ℝ} {u : ℝ}
    (h : Tendsto f l (𝓝 u)) (hu : u = π/2 ∨ u = -(π/2)) :
    Tendsto (fun z => well (f z)) l (𝓝 prW) := by
  have hd : (arc 0 u).det = prD := by
    rcases hu with rfl|rfl
    · exact (cut_det 0).1
    · exact (cut_det 0).2
  have ht : Tendsto (fun z => (arc 0 (f z)).det) l (𝓝 prD) := by
    rw [← hd]
    exact (show Continuous (fun a => (arc 0 a).det) by
      simp only [arc_det]; fun_prop).continuousAt.tendsto.comp h
  have := prD_pos
  exact tendsto_const_nhds.div (ht.sqrt.const_mul (2*π)) (by positivity)

theorem gate_integral :
    (∫ x : ℝ, (2/(π*√prD) * Real.exp (-(1/(2*prD))*x^2)) *
       (Real.exp (-x^2)/√π)) = prK := by
  have he : (fun x : ℝ => (2/(π*√prD) * Real.exp (-(1/(2*prD))*x^2)) *
       (Real.exp (-x^2)/√π)) =
      (fun x => (2/(π*√prD)/√π)*Real.exp (-(1+1/(2*prD))*x^2)) := by
    funext x
    rw [show -(1+1/(2*prD))*x^2 = -(1/(2*prD))*x^2 + -x^2 by ring,Real.exp_add]
    ring
  have := prD_pos
  rw [he,integral_const_mul,integral_gaussian,Real.sqrt_div pi_pos.le,prK]
  field_simp
  ring

end Rotating
end Pair
end BridgeSpectrum
