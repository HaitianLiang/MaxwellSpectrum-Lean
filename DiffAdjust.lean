import DiffScalar

/-! Control of the centering error by the constant test in the extended localization estimate. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


variable (hn : 3 ≤ n) {T r δ b : ℝ} (ht : 0 < T)

theorem scalar_local (h : SmoothBounds hn T r δ b) (v : Jet hn T) (hv : v ∈ coreSet hn T) :
    ‖valueMap hn T v‖^2 - ‖scoreMap hn ht r v‖^2 ≤
      δ^2 * ‖valueMap hn T v‖^2 + b * jetCost hn v := by
  obtain ⟨f,hf,he⟩ := hv
  rw [test_energy hn he,scores_eq hn ht r he,moment_eq hn he]
  exact h.localize f hf

theorem scalar_lower (h : SmoothBounds hn T r δ b) (v : Jet hn T) (hv : v ∈ coreSet hn T) :
    completeForm n (conductanceScale hn T) (scoreMap hn ht r v) ≤ (1+δ) * jetCost hn v := by
  obtain ⟨f,hf,he⟩ := hv
  rw [test_energy hn he,scores_eq hn ht r he]
  exact h.lower f hf

theorem constant_error (h : SmoothBounds hn T r δ b) :
    ‖trialAvg (unitWell hn ht r) - massCoeff hn ht r • unitMass hn ht‖ ≤ δ := by
  have hh := extend_local hn ht h.small h.loss h.radius h.disjoint (scalar_local hn ht h)
    (constantMode hn ht)
  rw [constant_energy,constant_value,unitMass_norm,mul_one,mul_zero,Real.sqrt_zero,add_zero] at hh
  exact avg_well_error hn ht h.radius h.disjoint hh

theorem avg_error {v : Fin n → formDomain hn T}
    (hv : ∀ i, ‖inclusion hn T (v i) - unitWell hn ht r i‖ ≤ δ) :
    ‖inclusion hn T (trialAvg v) - trialAvg (unitWell hn ht r)‖ ≤ δ := by
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  rw [trialAvg,trialAvg,map_smul,map_sum,← smul_sub,← sum_sub_distrib,norm_smul,
    Real.norm_of_nonneg (inv_pos.mpr hp).le]
  have h := (norm_sum_le _ _).trans (sum_le_sum (s := Finset.univ) (fun i _ => hv i))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  exact (mul_le_mul_of_nonneg_left h (inv_pos.mpr hp).le).trans
    (by rw [inv_mul_cancel_left₀ hp.ne'])

theorem adjusted_error (h : SmoothBounds hn T r δ b) {v : Fin n → formDomain hn T}
    (hv : ∀ i, ‖inclusion hn T (v i) - unitWell hn ht r i‖ ≤ δ) (i : Fin n) :
    ‖inclusion hn T (adjusted hn ht (massCoeff hn ht r) v i) - unitWell hn ht r i‖ ≤ 3*δ := by
  let z := trialAvg (unitWell hn ht r)
  let L := inclusion hn T
  let a := massCoeff hn ht r
  have he : L (adjusted hn ht a v i) - unitWell hn ht r i =
      (L (v i) - unitWell hn ht r i) - (L (trialAvg v) - z) - (z - a • unitMass hn ht) := by
    unfold L
    rw [adjusted,map_add,map_sub,map_smul,constant_value]
    abel
  rw [he]
  exact (norm_sub_le _ _).trans
    ((add_le_add ((norm_sub_le _ _).trans (add_le_add (hv i) (avg_error hn ht hv)))
      (constant_error hn ht h)).trans (by linarith))

end Roots
end MaxwellNetwork
