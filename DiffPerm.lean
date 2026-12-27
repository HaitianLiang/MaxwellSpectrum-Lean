import DiffPinning

/-! Permutation action on the product probability space, the cover and the quotient. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

def reindex {X : Type*} (σ : Perm n) (x : Fin n → X) := x ∘ σ

theorem reindex_meas {X : Type*} [MeasurableSpace X] (σ : Perm n) :
    Measurable (reindex (X := X) σ) := measurable_pi_lambda _ fun i => measurable_pi_apply (σ i)

theorem reindex_preserves {X : Type*} [MeasurableSpace X] (m : Measure X)
    [SigmaFinite m] (σ : Perm n) : MeasurePreserving (reindex σ)
      (Measure.pi fun _ => m) (Measure.pi fun _ => m) := by
  refine ⟨reindex_meas _,?_⟩
  symm
  apply Measure.pi_eq
  intro s hs
  have he : reindex σ ⁻¹' (Set.univ.pi s) = Set.univ.pi (fun i => s (σ.symm i)) := by
    ext x
    simp only [Set.mem_preimage,Set.mem_pi,Set.mem_univ,forall_true_left,reindex,Function.comp_apply]
    constructor
    · intro h i
      simpa using h (σ.symm i)
    intro h i
    have he := h (σ i)
    rw [σ.symm_apply_apply i] at he
    exact he
  rw [Measure.map_apply (reindex_meas σ) (MeasurableSet.univ_pi hs),he,Measure.pi_pi]
  exact Equiv.prod_comp σ.symm (fun j => m (s j))

def seedPerm (σ : Perm n) : Seeds n → Seeds n := Prod.map (reindex σ) (reindex σ)
theorem seed_preserves (σ : Perm n) : MeasurePreserving (seedPerm σ) (sourceLaw n) (sourceLaw n) :=
  (reindex_preserves probability σ).prod (reindex_preserves probability σ)

def coverPerm (σ : Perm n) (x : Cover n) : Cover n := (reindex σ x.1,reindex σ x.2)
def fullPerm (hn : 3 ≤ n) (σ : Perm n) (x : Full n) :=
  quotientPoint (coverPerm σ (liftState hn x))

theorem perm_respects (σ : Perm n) {x y : Cover n} (h : quotientPoint x = quotientPoint y) :
    quotientPoint (coverPerm σ x) = quotientPoint (coverPerm σ y) := by
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  obtain ⟨z,hz,he⟩ : (lattice n).r x.1 y.1 := Quotient.exact h₁
  exact Prod.ext (Quotient.sound ⟨z ∘ σ,(Equiv.sum_comp σ z).trans hz,fun i => he (σ i)⟩)
    (congrArg (reindex σ) h₂)

theorem full_project (hn : 3 ≤ n) (σ : Perm n) (x : Cover n) :
    fullPerm hn σ (quotientPoint x) = quotientPoint (coverPerm σ x) :=
  perm_respects σ (liftState_spec hn _)

theorem full_meas (hn : 3 ≤ n) (σ : Perm n) : Measurable (fullPerm hn σ) :=
  quotient_meas.comp (((reindex_meas _).comp (liftState_meas hn).fst).prodMk
    ((reindex_meas _).comp (liftState_meas hn).snd))

theorem full_total (hn : 3 ≤ n) (σ : Perm n) (x : Full n) :
    totalAngle (fullPerm hn σ x).1 = totalAngle x.1 := by
  conv => rhs; rw [← liftState_spec hn x]
  exact Equiv.sum_comp σ (liftState hn x).1

def relabel (hn : 3 ≤ n) (σ : Perm n) (x : State n) : State n :=
  ⟨fullPerm hn σ x.val,(full_total hn σ x.val).trans x.property⟩

theorem relabel_meas (hn : 3 ≤ n) (σ : Perm n) : Measurable (relabel hn σ) :=
  ((full_meas hn σ).comp measurable_subtype_coe).subtype_mk

theorem relabel_inverse (hn : 3 ≤ n) (σ : Perm n) (x : State n) :
    relabel hn σ.symm (relabel hn σ x) = x := by
  apply Subtype.ext
  change fullPerm hn σ.symm (quotientPoint (coverPerm σ (liftState hn x.val))) = x.val
  rw [full_project]
  have h (u : Cover n) : coverPerm σ.symm (coverPerm σ u) = u := by
    simp [coverPerm,reindex,Function.comp_def]
  rw [h,liftState_spec]

end Roots
end MaxwellNetwork
