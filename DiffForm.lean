import DiffIndicator
import RootMultiplicity

/-! Link to the spectral comparison: derive its permutation hypothesis from stability of the form and concrete well averages. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


open scoped RealInnerProductSpace

variable {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  {hn : 3 ≤ n} {T : ℝ} (ht : 0 < T) {L : D →L[ℝ] Physical hn T}
  {c δ b : ℝ}

/-- Stability of the energy domain under actual composition of functions.
This property is still required of the closed form. -/
def StableDomain (ht : 0 < T) (L : D →L[ℝ] Physical hn T) : Prop :=
  ∀ (σ : Perm n) (x : D), ∃ y : D, L y = pull hn ht σ (L x) ∧ energy L y = energy L x

theorem lift_unitary (hi : Function.Injective L) (hs : StableDomain ht L) (σ : Perm n) :
    ∃ U : D ≃ₗᵢ[ℝ] D, ∀ x, L (U x) = pull hn ht σ (L x) := by
  choose u hu he using hs σ
  let V : D →ₗᵢ[ℝ] D :=
    { toFun := u
      map_add' := by
        intro x y
        apply hi
        rw [hu,map_add,map_add,map_add,hu,hu]
      map_smul' := by
        intro a x
        apply hi
        simp only [hu,map_smul,RingHom.id_apply]
      norm_map' := by
        intro x
        change ‖u x‖ = ‖x‖
        have h := he x
        rw [energy,energy,hu,(pull hn ht σ).norm_map] at h
        nlinarith [norm_nonneg x,norm_nonneg (u x)] }
  have hv : Function.Surjective V := by
    intro y
    obtain ⟨x,hx,_⟩ := hs σ.symm y
    refine ⟨x,hi ?_⟩
    change L (u x) = L y
    rw [hu,hx,pull_cancel]
  exact ⟨LinearIsometryEquiv.ofSurjective V hv,hu⟩

variable (C : Comparison L.toLinearMap (energy L) (completeForm n c) δ b)

theorem permutes_of_wells (hs : StableDomain ht L) (r : ℝ)
    (hp : ∀ x i, C.P x i = ⟪L x,unitWell hn ht r i⟫) : Permutes C := by
  intro σ
  have hi : Function.Injective L := C.incl
  obtain ⟨U,hu⟩ := lift_unitary ht hi hs σ.symm
  refine ⟨U,fun x y => ?_,fun x i => ?_⟩
  · rw [hu,hu,physical_inner]
  rw [hp,hp,hu,pull_coefficient,unitWell_perm,Equiv.symm_symm]

theorem physical_multiplicity [CompleteSpace D] (hs : StableDomain ht L) (r : ℝ)
    (hp : ∀ x i, C.P x i = ⟪L x,unitWell hn ht r i⟫)
    (hq : ∀ x, 0 ≤ energy L x) (hc : 0 < c) (hd : δ ≤ 1/8) (hb : b*(n*c) ≤ 1/64) :
    0 < lowValue L 1 ∧
    (∀ j : Fin n, 0 < j.val → lowValue L j.val = lowValue L 1) ∧
    Module.finrank ℝ (weakSpace L (lowValue L 1)) = n - 1 ∧
    (∀ s x, WeakMode L s x → x ≠ 0 → 0 < s → s ≤ 1/(4*b) → s = lowValue L 1) :=
  exact_multiplicity C hq hc (by omega) hd hb (permutes_of_wells ht C hs r hp)

end Roots
end MaxwellNetwork
