import DiffConvex

/-! One admissible near-well trial suffices for the full equivariant family. No invariance of the initial trial is assumed. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


variable (hn : 3 ≤ n) {T r ε A : ℝ} (ht : 0 < T)

theorem candidate_transform {i : Fin n} {x : formDomain hn T}
    (hx : x ∈ candidates hn ht r ε A i) (σ : Perm n) :
    ∃ y ∈ candidates hn ht r ε A (σ i), ‖y‖ = ‖x‖ ∧
      inclusion hn T y = pull hn ht σ (inclusion hn T x) := by
  obtain ⟨U,hu,he⟩ := domain_symmetry hn ht σ
  refine ⟨U x,⟨?_,by rw [he]; exact hx.2⟩,U.norm_map x,hu x⟩
  rw [hu,← unitWell_perm hn ht r σ i,← map_sub,(pull hn ht σ).norm_map]
  exact hx.1

theorem single_orbit (h : (candidates hn ht r ε A (originIndex hn)).Nonempty) :
    ∃ v : Fin n → formDomain hn T, trialOrbit hn ht v ∧
      ∀ i, v i ∈ candidates hn ht r ε A i := by
  have hne (i : Fin n) : (candidates hn ht r ε A i).Nonempty := by
    obtain ⟨x,hx⟩ := h
    obtain ⟨y,hy,_⟩ := candidate_transform hn ht hx (Equiv.swap (originIndex hn) i)
    rw [Equiv.swap_apply_left] at hy
    exact ⟨y,hy⟩
  have he (i : Fin n) := unique_nearest_zero (candidates_closed hn ht r ε A i)
    (candidates_convex hn ht r ε A i) (hne i)
  unfold ExistsUnique at he
  choose v hv using he
  refine ⟨v,?_,fun i => (hv i).1.1⟩
  intro σ i
  obtain ⟨y,hy,h₁,h₂⟩ := candidate_transform hn ht (hv i).1.1 σ
  have hmin (z : formDomain hn T) (hz : z ∈ candidates hn ht r ε A (σ i)) : ‖y‖ ≤ ‖z‖ := by
    obtain ⟨w,hw,h₃,_⟩ := candidate_transform hn ht hz σ.symm
    rw [σ.symm_apply_apply] at hw
    rw [h₁,← h₃]
    exact (hv i).1.2 _ hw
  rw [← h₂,(hv (σ i)).2 y ⟨hy,hmin⟩]

theorem unitMass_perm (σ : Perm n) : pull hn ht σ (unitMass hn ht) = unitMass hn ht := by
  apply Lp.ext
  filter_upwards [pull_repr hn ht σ (unitMass hn ht),
    (maxwell_invariant hn ht σ).quasiMeasurePreserving.ae (unitMass_repr hn ht),
    unitMass_repr hn ht] with z hz h₁ h₂
  rw [hz,Function.comp_apply,h₁,h₂]

end Roots
end MaxwellNetwork
