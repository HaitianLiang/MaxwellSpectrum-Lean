import Endpoint
/-! Closing a core of test functions with finitely many derivatives.
Adjoint identities on a dense test set imply closability. -/
noncomputable section
open Filter MeasureTheory
open scoped Topology RealInnerProductSpace
namespace BridgeSpectrum

structure Core (U H : Type*) [AddCommGroup U] [Module ℝ U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (k : ℕ) where
  eval : U →ₗ[ℝ] H
  grad : Fin k → U →ₗ[ℝ] H
  dense : DenseRange eval
  parts : ∀ i y, ∃ a : H, ∀ x, ⟪grad i x,eval y⟫ = ⟪eval x,a⟫

namespace Core
variable {U H : Type*} [AddCommGroup U] [Module ℝ U]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {k : ℕ} (F : Core U H k)

abbrev Ambient (H : Type*) (k : ℕ) := PiLp 2 (fun _ : Fin (k+1) => H)
def jet : U →ₗ[ℝ] Ambient H k where
  toFun x := (WithLp.equiv 2 (Fin (k+1) → H)).symm
    (Fin.cons (α := fun _ => H) (F.eval x) (fun i => F.grad i x))
  map_add' := by
    intro x y
    apply PiLp.ext
    intro i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  map_smul' := by
    intro a x
    apply PiLp.ext
    intro i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

abbrev domain := (LinearMap.range F.jet).topologicalClosure

instance domain_complete [CompleteSpace H] : CompleteSpace F.domain := by
  letI : CompleteSpace (Ambient H k) := inferInstanceAs (CompleteSpace (Fin (k+1) → H))
  exact (LinearMap.range F.jet).isClosed_topologicalClosure.completeSpace_coe

def evaluation : F.domain →L[ℝ] H :=
  (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin (k+1) => H) 0).comp F.domain.subtypeL

def derivative (i : Fin k) : F.domain →ₗ[ℝ] H :=
  ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin (k+1) => H) i.succ).comp F.domain.subtypeL).toLinearMap

theorem graph_norm (x : F.domain) :
    ‖x‖^2 = ‖F.evaluation x‖^2 + ∑ i, ‖F.derivative i x‖^2 := by
  change ‖(x.val : Ambient H k)‖^2 = _
  rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_succ]
  rfl

theorem graph_inner (x y : F.domain) :
    ⟪x,y⟫ = ⟪F.evaluation x,F.evaluation y⟫ + ∑ i, ⟪F.derivative i x,F.derivative i y⟫ := by
  change ⟪(x.val : Ambient H k),y.val⟫ = _
  rw [PiLp.inner_apply,Fin.sum_univ_succ]
  rfl

theorem graph_dense : DenseRange F.evaluation := by
  apply F.dense.mono
  rintro _ ⟨x,rfl⟩
  refine ⟨⟨F.jet x,subset_closure (show F.jet x ∈ LinearMap.range F.jet from ⟨x,rfl⟩)⟩,?_⟩
  change F.jet x 0 = F.eval x
  simp [jet]

theorem closed_parts (i : Fin k) (y : U) :
    ∃ a : H, ∀ x, ⟪F.derivative i x,F.eval y⟫ = ⟪F.evaluation x,a⟫ := by
  obtain ⟨a,ha⟩ := F.parts i y
  let S := {z : Ambient H k | ⟪z i.succ,F.eval y⟫ = ⟪z 0,a⟫}
  have hS : IsClosed S := by
    apply isClosed_eq
    · exact (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin (k+1) => H) i.succ).continuous.inner continuous_const
    · exact (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin (k+1) => H) 0).continuous.inner continuous_const
  have sub : (LinearMap.range F.jet : Set (Ambient H k)) ⊆ S := by
    rintro _ ⟨x,rfl⟩
    change ⟪F.jet x i.succ,F.eval y⟫ = ⟪F.jet x 0,a⟫
    simpa [jet] using ha x
  exact ⟨a,fun x => closure_minimal sub hS x.property⟩

theorem evaluation_injective : Function.Injective F.evaluation := by
  intro x y he
  apply Subtype.ext
  apply PiLp.ext
  intro j
  refine Fin.cases he (fun i => ?_) j
  have hh : ∀ z : H, ⟪F.derivative i x,z⟫ = ⟪F.derivative i y,z⟫ := by
    intro z
    refine F.dense.induction_on (p := fun a => ⟪F.derivative i x,a⟫ = ⟪F.derivative i y,a⟫) z ?_ ?_
    · exact isClosed_eq (continuous_const.inner continuous_id)
        (continuous_const.inner continuous_id)
    · intro a
      obtain ⟨w,hw⟩ := F.closed_parts i a
      rw [hw,hw,he]
  have hv := hh (F.derivative i x - F.derivative i y)
  have hq : ‖F.derivative i x - F.derivative i y‖^2 = 0 := by
    rw [← real_inner_self_eq_norm_sq,inner_sub_left,hv,sub_self]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hq))

theorem null {x : F.domain} (hx : ∀ i, F.derivative i x = 0) :
    WeakMode F.evaluation 0 x := by
  intro y
  simp [F.graph_inner x y,hx]

end Core
end BridgeSpectrum
