import DiffDomain

/-! Permutation invariance for the concrete closed energy realization. The domain symmetry is proved from the curves. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


open scoped RealInnerProductSpace

variable (hn : 3 ≤ n) {T : ℝ} (ht : 0 < T)

theorem graph_perm (σ : Perm n) {v : Jet hn T} (hv : v ∈ jetGraph hn T) :
    jets hn ht σ v ∈ jetGraph hn T := by
  let S := Submodule.span ℝ (coreSet hn T)
  have hi : S ≤ S.comap (jets hn ht σ).toLinearMap := by
    refine Submodule.span_le.mpr ?_
    intro x hx
    exact Submodule.subset_span (core_perm hn ht σ hx)
  have h : Set.MapsTo (jets hn ht σ) (S : Set (Jet hn T)) S := fun _ hx => hi hx
  exact h.closure (jets hn ht σ).continuous hv

theorem vertical_perm (σ : Perm n) {v : Jet hn T} (hv : v ∈ vertical hn T) :
    jets hn ht σ v ∈ vertical hn T := by
  refine ⟨graph_perm hn ht σ hv.1,?_⟩
  change pull hn ht σ (v none) = 0
  rw [show v none = 0 from hv.2,map_zero]

theorem domain_perm (σ : Perm n) {v : Jet hn T} (hv : v ∈ formDomain hn T) :
    jets hn ht σ v ∈ formDomain hn T := by
  refine ⟨graph_perm hn ht σ hv.1,(Submodule.mem_orthogonal' _ _).mpr ?_⟩
  intro w hw
  have h := (Submodule.mem_orthogonal' _ _).mp hv.2 _ (vertical_perm hn ht σ.symm hw)
  have e := (jets hn ht σ).inner_map_map v (jets hn ht σ.symm w)
  rw [jets_inverse] at e
  exact e.trans h

theorem concrete_stability : StableDomain ht (inclusion hn T) := by
  intro σ x
  let y : formDomain hn T := ⟨jets hn ht σ x.val,domain_perm hn ht σ x.property⟩
  have h : inclusion hn T y = pull hn ht σ (inclusion hn T x) := rfl
  have he : ‖y‖ = ‖x‖ := (jets hn ht σ).norm_map _
  exact ⟨y,h,by rw [energy,energy,he,h,(pull hn ht σ).norm_map]⟩

theorem domain_symmetry (σ : Perm n) :
    ∃ U : formDomain hn T ≃ₗᵢ[ℝ] formDomain hn T,
      (∀ x, inclusion hn T (U x) = pull hn ht σ (inclusion hn T x)) ∧
      (∀ x, energy (inclusion hn T) (U x) = energy (inclusion hn T) x) := by
  obtain ⟨U,hU⟩ := lift_unitary ht (inclusion_inj hn T) (concrete_stability hn ht) σ
  refine ⟨U,hU,fun x => ?_⟩
  rw [energy,energy,hU,U.norm_map,(pull hn ht σ).norm_map]

def conductanceScale (hn : 3 ≤ n) (T : ℝ) := scale (geometricAlpha hn) T

theorem concrete_multiplicity {δ b r : ℝ}
    (C : Comparison (inclusion hn T).toLinearMap (energy (inclusion hn T))
      (completeForm n (conductanceScale hn T)) δ b)
    (hp : ∀ x i, C.P x i = ⟪inclusion hn T x,unitWell hn ht r i⟫)
    (hd : δ ≤ 1/8) (hb : b*(n*conductanceScale hn T) ≤ 1/64) :
    0 < lowValue (inclusion hn T) 1 ∧
    (∀ j : Fin n, 0 < j.val → lowValue (inclusion hn T) j.val = lowValue (inclusion hn T) 1) ∧
    Module.finrank ℝ (weakSpace (inclusion hn T) (lowValue (inclusion hn T) 1)) = n - 1 ∧
    (∀ s x, WeakMode (inclusion hn T) s x → x ≠ 0 → 0 < s → s ≤ 1/(4*b) →
      s = lowValue (inclusion hn T) 1) :=
  physical_multiplicity ht C (concrete_stability hn ht) r hp (energy_positive _ _)
    (scale_pos (geometricAlpha_pos hn) ht) hd hb

end Roots
end MaxwellNetwork
