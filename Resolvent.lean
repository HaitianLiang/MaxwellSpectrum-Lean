import Band
import Mathlib.Analysis.InnerProductSpace.LaxMilgram

/-! Construct the form resolvent by Lax--Milgram. Its range in H may be
a proper subspace, as happens for the graph lift. -/
noncomputable section
open scoped RealInnerProductSpace
namespace BridgeSpectrum
variable {D H K : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]

structure Form (D H : Type*) [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  L : D →L[ℝ] H
  B : D →L[ℝ] D →L[ℝ] ℝ
  symm : ∀ x y, B x y = B y x
  pos : ∀ x, 0 ≤ B x x
  closed : ∀ x, ‖x‖^2 ≤ ‖L x‖^2 + B x x

namespace Form
variable (A : Form D H)
def q (x : D) : ℝ := A.B x x

def realIP (U : Type*) [NormedAddCommGroup U] [InnerProductSpace ℝ U] :
    U →L[ℝ] U →L[ℝ] ℝ := innerSL ℝ

def graphNorm (L : D →L[ℝ] H) (hc : ∀ x, 0 ≤ energy L x) : Form D H where
  L := L
  B := realIP D - (realIP H).bilinearComp L L
  symm := by
    intro x y
    change ⟪x,y⟫ - ⟪L x,L y⟫ = ⟪y,x⟫ - ⟪L y,L x⟫
    rw [real_inner_comm x y,real_inner_comm (L x) (L y)]
  pos := by
    intro x
    change 0 ≤ ⟪x,x⟫ - ⟪L x,L x⟫
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
    exact hc x
  closed := by
    intro x
    change ‖x‖^2 ≤ ‖L x‖^2 + (⟪x,x⟫ - ⟪L x,L x⟫)
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
    linarith

theorem graphNorm_q (L : D →L[ℝ] H) (hc : ∀ x, 0 ≤ energy L x) :
    (graphNorm L hc).q = energy L := by
  ext x
  change ⟪x,x⟫ - ⟪L x,L x⟫ = energy L x
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  rfl

def lift (J : K →ₗᵢ[ℝ] H) (B : K →L[ℝ] K →L[ℝ] ℝ)
    (hs : ∀ x y, B x y = B y x) (hp : ∀ x, 0 ≤ B x x) : Form K H where
  L := J.toContinuousLinearMap
  B := B
  symm := hs
  pos := hp
  closed := by
    intro x
    change ‖x‖^2 ≤ ‖J x‖^2 + B x x
    rw [J.norm_map]
    exact le_add_of_nonneg_right (hp _)

def shifted (s : ℝ) : D →L[ℝ] D →L[ℝ] ℝ :=
  (realIP H).bilinearComp A.L A.L + s • A.B

theorem coercive {s : ℝ} (hs : 0 < s) : IsCoercive (A.shifted s) := by
  refine ⟨min 1 s,lt_min (by norm_num) hs,?_⟩
  intro x
  change min 1 s * ‖x‖ * ‖x‖ ≤ ⟪A.L x,A.L x⟫ + s*A.B x x
  rw [real_inner_self_eq_norm_sq, mul_assoc, ← sq]
  apply le_trans (mul_le_mul_of_nonneg_left (A.closed x) (le_min zero_le_one hs.le))
  rw [mul_add]
  exact add_le_add (mul_le_of_le_one_left (sq_nonneg _) (min_le_left _ _))
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (A.pos x))

variable [CompleteSpace D] [CompleteSpace H] {s : ℝ}

def solve (hs : 0 < s) : H →L[ℝ] D :=
  (A.coercive hs).continuousLinearEquivOfBilin.symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.adjoint A.L)

def R (hs : 0 < s) : H →L[ℝ] H := A.L.comp (A.solve hs)

theorem weak (hs : 0 < s) (z : H) (y : D) :
    ⟪A.R hs z,A.L y⟫ + s*A.B (A.solve hs z) y = ⟪z,A.L y⟫ := by
  change A.shifted s (A.solve hs z) y = _
  rw [← (A.coercive hs).continuousLinearEquivOfBilin_apply]
  unfold solve
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearMap.adjoint_inner_left]

theorem diagonal (hs : 0 < s) (z : H) :
    ‖A.R hs z‖^2 + s*A.q (A.solve hs z) = ⟪z,A.R hs z⟫ := by
  rw [← real_inner_self_eq_norm_sq]
  exact A.weak hs z (A.solve hs z)

theorem positive (hs : 0 < s) (z : H) :
    ‖A.R hs z‖^2 ≤ ⟪z,A.R hs z⟫ := by
  rw [← A.diagonal hs]
  exact le_add_of_nonneg_right (mul_nonneg hs.le (A.pos _))

theorem contract (hs : 0 < s) (z : H) : ‖A.R hs z‖ ≤ ‖z‖ := by
  have h := (A.positive hs z).trans (real_inner_le_norm _ _)
  nlinarith [norm_nonneg z,norm_nonneg (A.R hs z)]

theorem norm_R (hs : 0 < s) : ‖A.R hs‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
    rw [one_mul]; exact A.contract hs z

theorem symmetric (hs : 0 < s) (z w : H) :
    ⟪A.R hs z,w⟫ = ⟪z,A.R hs w⟫ := by
  rw [real_inner_comm w]
  change ⟪w,A.L (A.solve hs z)⟫ = ⟪z,A.L (A.solve hs w)⟫
  rw [← A.weak hs w,← A.weak hs z, A.symm]
  exact congrArg (· + s*A.B (A.solve hs z) (A.solve hs w)) (real_inner_comm _ _)

def cost (s : ℝ) (z : H) (x : D) : ℝ := ‖A.L x-z‖^2 + s*A.q x

theorem cost_zero (hs : 0 < s) (z : H) :
    A.cost s z (A.solve hs z) + ‖A.R hs z‖^2 + s*A.q (A.solve hs z) = ‖z‖^2 := by
  change ‖A.R hs z-z‖^2 + _ + _ + _ = _
  rw [norm_sub_sq_real,real_inner_comm z (A.R hs z)]
  linarith [A.diagonal hs z]

theorem apriori (hs : 0 < s) (z : H) :
    ‖A.R hs z-z‖ ≤ ‖z‖ ∧ s*A.q (A.solve hs z) ≤ ‖z‖^2 := by
  have he := A.cost_zero hs z
  change ‖A.R hs z-z‖^2 + s*A.q (A.solve hs z) + _ + _ = _ at he
  have hp : 0 ≤ s*A.q (A.solve hs z) := mul_nonneg hs.le (A.pos _)
  constructor
  · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    linarith [sq_nonneg ‖A.R hs z‖]
  · linarith [sq_nonneg ‖A.R hs z‖,sq_nonneg ‖A.R hs z-z‖]

theorem minimizer (hs : 0 < s) (z : H) (y : D) :
    ‖A.L y-A.R hs z‖^2 + A.cost s z (A.solve hs z) ≤ A.cost s z y := by
  have h := A.weak hs z y
  have hd := A.diagonal hs z
  have hp := mul_nonneg hs.le (A.pos (y-A.solve hs z))
  simp only [map_sub,ContinuousLinearMap.sub_apply] at hp
  rw [A.symm y (A.solve hs z)] at hp
  change ‖A.L y-A.R hs z‖^2 + (‖A.R hs z-z‖^2+s*A.q (A.solve hs z)) ≤
    ‖A.L y-z‖^2 + s*A.q y
  rw [norm_sub_sq_real,norm_sub_sq_real,norm_sub_sq_real,
    real_inner_comm (A.R hs z) (A.L y),real_inner_comm z (A.R hs z),
    real_inner_comm z (A.L y)]
  unfold q at *
  linarith
end Form
end BridgeSpectrum
