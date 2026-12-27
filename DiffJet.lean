import DiffCurve

/-! The graph of horizontal differentiation on spatially compact smooth functions and the isometric action on the value and derivative slots. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


open scoped ContDiff RealInnerProductSpace

def testClass (f : Full n → ℝ) : Prop :=
  ContDiff ℝ ∞ (f ∘ quotientPoint) ∧
    ∃ R : ℝ, 0 < R ∧ ∀ x : Full n, R ≤ ‖x.2‖ → f x = 0

theorem test_perm (hn : 3 ≤ n) {f : Full n → ℝ} (hf : testClass f) (σ : Perm n) :
    testClass (f ∘ fullPerm hn σ) := by
  obtain ⟨hd,R,hr,h⟩ := hf
  have hs : ContDiff ℝ ∞ (coverPerm σ) := by
    refine ContDiff.prodMk (contDiff_pi.mpr fun i => ?_) (contDiff_pi.mpr fun i => ?_)
    · exact (contDiff_apply ℝ ℝ (σ i)).comp contDiff_fst
    exact (contDiff_apply ℝ Point (σ i)).comp contDiff_snd
  have he : (f ∘ fullPerm hn σ) ∘ quotientPoint = (f ∘ quotientPoint) ∘ coverPerm σ := by
    funext z
    simp only [Function.comp_apply,full_project]
  refine ⟨he.symm ▸ hd.comp hs,R,hr,?_⟩
  intro x hx
  apply h
  change R ≤ ‖reindex σ x.2‖
  have hc : ‖reindex σ x.2‖ = ‖x.2‖ := by
    have hz : reindex σ (0 : Space n) = 0 := rfl
    simpa only [hz,dist_zero_right] using reindex_dist σ x.2 0
  rwa [hc]

abbrev Jet (hn : 3 ≤ n) (T : ℝ) := PiLp 2 (fun _ : Slot n => Physical hn T)

def coreSet (hn : 3 ≤ n) (T : ℝ) : Set (Jet hn T) :=
  {v | ∃ f : Full n → ℝ, testClass f ∧ ∀ j, ∀ᵐ x ∂maxwellMeasure hn T, v j x = component hn f x j}

variable (hn : 3 ≤ n) {T : ℝ} (ht : 0 < T)

def jets (σ : Perm n) : Jet hn T →ₗᵢ[ℝ] Jet hn T where
  toFun v := (WithLp.equiv 2 _).symm fun j => pull hn ht σ (v (slotPerm σ j))
  map_add' v w := by
    apply PiLp.ext
    intro j
    change pull hn ht σ (v _ + w _) = pull hn ht σ (v _) + pull hn ht σ (w _)
    rw [map_add]
  map_smul' a v := by
    apply PiLp.ext
    intro j
    change pull hn ht σ (a • v _) = a • pull hn ht σ (v _)
    rw [map_smul]
  norm_map' v := by
    rw [PiLp.norm_eq_of_L2,PiLp.norm_eq_of_L2 v]
    congr 1
    change (∑ j, ‖pull hn ht σ (v (slotPerm σ j))‖^2) = _
    simp only [LinearIsometry.norm_map]
    exact Equiv.sum_comp (slotPerm σ) (fun j => ‖v j‖^2)

theorem jets_apply (σ : Perm n) (v : Jet hn T) (j : Slot n) :
    jets hn ht σ v j = pull hn ht σ (v (slotPerm σ j)) := rfl

theorem jets_inverse (σ : Perm n) (v : Jet hn T) :
    jets hn ht σ (jets hn ht σ.symm v) = v := by
  apply PiLp.ext
  intro j
  rw [jets_apply,jets_apply,pull_cancel]
  have h : slotPerm σ.symm (slotPerm σ j) = j := by
    rcases j with _|⟨i|i⟩
    · rfl
    · exact congrArg (fun k => some (Sum.inl k)) (σ.apply_symm_apply i)
    · exact congrArg (fun k => some (Sum.inr k)) (σ.apply_symm_apply i)
  rw [h]

theorem core_perm (σ : Perm n) {v : Jet hn T} (hv : v ∈ coreSet hn T) :
    jets hn ht σ v ∈ coreSet hn T := by
  obtain ⟨f,hf,h⟩ := hv
  refine ⟨f ∘ fullPerm hn σ,test_perm hn hf σ,fun j => ?_⟩
  rw [jets_apply]
  filter_upwards [pull_repr hn ht σ (v (slotPerm σ j)),
    (maxwell_invariant hn ht σ).quasiMeasurePreserving.ae (h (slotPerm σ j))] with x hx hx'
  rw [hx,Function.comp_apply,hx',component_perm]

end Roots
end MaxwellNetwork
