import DiffSymmetry
import Mathlib.MeasureTheory.Function.L2Space

/-! The physical L² action and equivariance of averaging coefficients in an equivariant family of test vectors. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


open scoped RealInnerProductSpace

abbrev Physical (hn : 3 ≤ n) (T : ℝ) := Lp ℝ 2 (maxwellMeasure hn T)

variable (hn : 3 ≤ n) {T : ℝ} (ht : 0 < T)

def pull (σ : Perm n) : Physical hn T →ₗᵢ[ℝ] Physical hn T :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (maxwell_invariant hn ht σ)

theorem pull_repr (σ : Perm n) (v : Physical hn T) :
    ⇑(pull hn ht σ v) =ᵐ[maxwellMeasure hn T] v ∘ relabel hn σ :=
  Lp.coeFn_compMeasurePreserving v (maxwell_invariant hn ht σ)

theorem pull_cancel (σ : Perm n) (v : Physical hn T) :
    pull hn ht σ (pull hn ht σ.symm v) = v := by
  apply Lp.ext
  filter_upwards [pull_repr hn ht σ (pull hn ht σ.symm v),
    (maxwell_invariant hn ht σ).quasiMeasurePreserving.ae (pull_repr hn ht σ.symm v)] with x hx he
  rw [hx]
  simp only [Function.comp_apply,he,relabel_inverse]

def unitary (σ : Perm n) : Physical hn T ≃ₗᵢ[ℝ] Physical hn T :=
  LinearIsometryEquiv.ofSurjective (pull hn ht σ)
    (fun v => ⟨pull hn ht σ.symm v,pull_cancel hn ht σ v⟩)

theorem physical_inner (σ : Perm n) (v w : Physical hn T) :
    ⟪pull hn ht σ v,pull hn ht σ w⟫ = ⟪v,w⟫ :=
  (unitary hn ht σ).inner_map_map _ _

theorem pull_coefficient (σ : Perm n) (v w : Physical hn T) :
    ⟪pull hn ht σ v,w⟫ = ⟪v,pull hn ht σ.symm w⟫ := by
  have h := physical_inner hn ht σ v (pull hn ht σ.symm w)
  rw [pull_cancel] at h
  exact h

end Roots
end MaxwellNetwork
