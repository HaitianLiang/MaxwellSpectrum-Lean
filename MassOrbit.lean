import MassProjection

/-! Permutation invariance of the variational trace and of its polarized gradient Gram matrix. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


open scoped RealInnerProductSpace
variable (hn : 3 ≤ n) {T r : ℝ} (ht : 0 < T)

theorem trace_transport (ht : 0 < T) (r : ℝ) (σ : Perm n) {a b : Coord n}
    (ha : ∀ i, b (σ i) = a i) :
    traceSet hn T r a ⊆ traceSet hn T r b := by
  rintro _ ⟨u,hu,rfl⟩
  obtain ⟨v,hv,he⟩ := concrete_stability hn ht σ u
  refine ⟨v,?_,he⟩
  intro j
  obtain ⟨i,rfl⟩ := σ.surjective j
  rw [ha,hv]
  filter_upwards [pull_repr hn ht σ (inclusion hn T u),
    (maxwell_invariant hn ht σ).quasiMeasurePreserving.ae (hu i)] with x hx hy
  intro hw
  rw [hx]
  exact hy (show x ∈ relabel hn σ ⁻¹' well r i by rwa [perm_well])

theorem trace_permutation (ht : 0 < T) (r : ℝ) (σ : Perm n) {a b : Coord n}
    (ha : ∀ i, b (σ i) = a i) :
    traceEnergy hn T r b = traceEnergy hn T r a := by
  have h : traceSet hn T r a = traceSet hn T r b :=
    le_antisymm (trace_transport hn ht r σ ha) (trace_transport hn ht r σ.symm
      (fun i => by simpa using (ha (σ.symm i)).symm))
  rw [traceEnergy,traceEnergy,h]

theorem trace_diag (ht : 0 < T) {v : Fin n → formDomain hn T}
    (hv : ∀ i, prescribes hn r (axis i) (v i)) (σ : Perm n) (i : Fin n) :
    ‖traceGrad hn T r (v (σ i))‖^2 = ‖traceGrad hn T r (v i)‖^2 := by
  rw [← gradient_minimum hn (hv _),← gradient_minimum hn (hv _)]
  exact trace_permutation hn ht r σ (fun k => by simp [axis])

theorem trace_gram (ht : 0 < T) {v : Fin n → formDomain hn T}
    (hv : ∀ i, prescribes hn r (axis i) (v i)) (σ : Perm n) (i j : Fin n) :
    ⟪traceGrad hn T r (v (σ i)),traceGrad hn T r (v (σ j))⟫ =
    ⟪traceGrad hn T r (v i),traceGrad hn T r (v j)⟫ := by
  have he := trace_permutation hn ht r σ (a := axis i-axis j) (b := axis (σ i)-axis (σ j))
    (fun k => by simp [axis])
  rw [gradient_minimum hn (prescribed_sub hn (hv _) (hv _)),
    gradient_minimum hn (prescribed_sub hn (hv _) (hv _)),map_sub,map_sub,
    norm_sub_sq_real,norm_sub_sq_real,trace_diag hn ht hv σ i,trace_diag hn ht hv σ j] at he
  linarith

theorem trace_const (ht : 0 < T) (r : ℝ) : traceEnergy hn T r (fun _ => 1) = 0 := by
  have hc : prescribes hn r (fun _ => 1) (constantMode hn ht) := by
    intro i
    rw [constant_value]
    exact (unitMass_repr hn ht).mono fun x hx _ => hx
  exact le_antisymm ((trace_competitor hn hc).trans (constant_energy hn ht).le)
    (by rw [gradient_minimum hn hc]; exact sq_nonneg _)

end Roots
end MaxwellNetwork
