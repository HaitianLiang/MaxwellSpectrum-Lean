import DiffJet

/-! Closed energy by taking the least-norm representative in the closed graph relation. No closability axiom is used. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


open scoped RealInnerProductSpace

def jetGraph (hn : 3 ≤ n) (T : ℝ) : Submodule ℝ (Jet hn T) :=
  (Submodule.span ℝ (coreSet hn T)).topologicalClosure

def valueMap (hn : 3 ≤ n) (T : ℝ) : Jet hn T →L[ℝ] Physical hn T :=
  PiLp.proj 2 (fun _ : Slot n => Physical hn T) none

def vertical (hn : 3 ≤ n) (T : ℝ) : Submodule ℝ (Jet hn T) :=
  jetGraph hn T ⊓ LinearMap.ker (valueMap hn T).toLinearMap

def formDomain (hn : 3 ≤ n) (T : ℝ) : Submodule ℝ (Jet hn T) :=
  jetGraph hn T ⊓ (vertical hn T)ᗮ

theorem graph_closed (hn : 3 ≤ n) (T : ℝ) : IsClosed (jetGraph hn T : Set (Jet hn T)) :=
  Submodule.isClosed_topologicalClosure _

theorem vertical_closed (hn : 3 ≤ n) (T : ℝ) : IsClosed (vertical hn T : Set (Jet hn T)) :=
  (graph_closed hn T).inter (ContinuousLinearMap.isClosed_ker (valueMap hn T))

theorem domain_closed (hn : 3 ≤ n) (T : ℝ) : IsClosed (formDomain hn T : Set (Jet hn T)) :=
  (graph_closed hn T).inter (Submodule.isClosed_orthogonal _)

instance jet_complete (hn : 3 ≤ n) (T : ℝ) : CompleteSpace (Jet hn T) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Slot n => Physical hn T)
  let U : Jet hn T ≃ᵤ (Slot n → Physical hn T) :=
    { toEquiv := e.toEquiv
      uniformContinuous_toFun := e.toContinuousLinearMap.uniformContinuous
      uniformContinuous_invFun := e.symm.toContinuousLinearMap.uniformContinuous }
  exact U.completeSpace_iff.mpr inferInstance

instance domain_complete (hn : 3 ≤ n) (T : ℝ) : CompleteSpace (formDomain hn T) :=
  (domain_closed hn T).completeSpace_coe

def inclusion (hn : 3 ≤ n) (T : ℝ) : formDomain hn T →L[ℝ] Physical hn T :=
  (valueMap hn T).comp (formDomain hn T).subtypeL

theorem value_apply (hn : 3 ≤ n) (T : ℝ) (v : Jet hn T) :
    valueMap hn T v = v none := rfl

theorem inclusion_inj (hn : 3 ≤ n) (T : ℝ) : Function.Injective (inclusion hn T) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have h : x.val ∈ vertical hn T := ⟨x.property.1,hx⟩
  exact Subtype.ext (Submodule.orthogonal_disjoint (vertical hn T) |>
    fun e => (Submodule.disjoint_def.mp e) x.val h x.property.2)

theorem minimal_lift (hn : 3 ≤ n) (T : ℝ) {v : Jet hn T} (hv : v ∈ jetGraph hn T) :
    ∃ x : formDomain hn T, inclusion hn T x = valueMap hn T v ∧
      ∀ w ∈ jetGraph hn T, valueMap hn T w = valueMap hn T v → ‖x‖ ≤ ‖w‖ := by
  haveI : CompleteSpace (vertical hn T) := (vertical_closed hn T).completeSpace_coe
  obtain ⟨y,hy,z,hz,he⟩ := (vertical hn T).exists_add_mem_mem_orthogonal v
  have hz' : z ∈ jetGraph hn T := by
    rw [show z = v-y by rw [he,add_sub_cancel_left]]
    exact (jetGraph hn T).sub_mem hv hy.1
  have h₁ : valueMap hn T z = valueMap hn T v := by
    rw [he,map_add,show valueMap hn T y = 0 from hy.2,zero_add]
  refine ⟨⟨z,hz',hz⟩,h₁,?_⟩
  intro w hw hw'
  have hk : w-z ∈ vertical hn T :=
    ⟨(jetGraph hn T).sub_mem hw hz',show valueMap hn T (w-z) = 0 by rw [map_sub,hw',h₁,sub_self]⟩
  have ho := (Submodule.mem_orthogonal' _ _).mp hz (w-z) hk
  have hp := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero z (w-z) ho
  rw [add_sub_cancel] at hp
  change ‖z‖ ≤ ‖w‖
  nlinarith [sq_nonneg ‖w-z‖,norm_nonneg w]

theorem energy_formula (hn : 3 ≤ n) (T : ℝ) (x : formDomain hn T) :
    energy (inclusion hn T) x = ∑ u : Dir n, ‖x.val (some u)‖^2 := by
  change ‖x.val‖^2 - ‖x.val none‖^2 = _
  rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_option,add_sub_cancel_left]

theorem energy_positive (hn : 3 ≤ n) (T : ℝ) (x : formDomain hn T) :
    0 ≤ energy (inclusion hn T) x := by
  rw [energy_formula]
  exact sum_nonneg fun _ _ => sq_nonneg _

end Roots
end MaxwellNetwork
