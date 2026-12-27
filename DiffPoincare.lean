import DiffEntries

/-! The optimal Poincaré rate for all smooth spatially compact functions on the Maxwell quotient. No membership in a closed form domain is required. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


variable (hn : 3 ≤ n) {T : ℝ} (ht : 0 < T)

def physicalVariance (T : ℝ) (f : Full n → ℝ) :=
  ∫ x, (f x.val - ∫ y, f y.val ∂maxwellMeasure hn T)^2 ∂maxwellMeasure hn T

def physicalEnergy (T : ℝ) (f : Full n → ℝ) :=
  ∑ u : Dir n, ∫ x, (deriv (fun s => f (curve hn x u s)) 0)^2 ∂maxwellMeasure hn T

def physicalRates (T : ℝ) : Set ℝ :=
  {s | ∀ f : Full n → ℝ, testClass f → s * physicalVariance hn T f ≤ physicalEnergy hn T f}

theorem test_variance {v : Jet hn T} {f : Full n → ℝ}
    (hv : ∀ j, ∀ᵐ x ∂maxwellMeasure hn T, v j x = component hn f x j) :
    centeredCost hn ht v = physicalVariance hn T f := by
  haveI := maxwell_probability hn ht
  have h : ⇑(v none) =ᵐ[maxwellMeasure hn T] (fun x => f x.val) := hv none
  rw [cost_integral,Pair.integratedVariance,value_apply,integral_congr_ae h,
    show (maxwellMeasure hn T).real Set.univ = 1 by simp,div_one,physicalVariance]
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [hx]

theorem test_energy {v : Jet hn T} {f : Full n → ℝ}
    (hv : ∀ j, ∀ᵐ x ∂maxwellMeasure hn T, v j x = component hn f x j) :
    jetCost hn v = physicalEnergy hn T f := by
  refine sum_congr rfl fun u _ => ?_
  rw [Pair.l2_square]
  exact integral_congr_ae ((hv (some u)).mono fun x hx => congrArg (fun z : ℝ => z^2) hx)

theorem same_rates : physicalRates hn T = rates (inclusion hn T) (constantMode hn ht) := by
  ext s
  rw [← core_iff]
  constructor
  · rintro h v ⟨f,hf,hv⟩
    rw [test_variance hn ht hv,test_energy hn hv]
    exact h f hf
  · intro h f hf
    obtain ⟨v,hv⟩ := core_representative hn ht hf
    rw [← test_variance hn ht hv,← test_energy hn hv]
    exact h v ⟨f,hf,hv⟩

def physicalGap (T : ℝ) := sSup (physicalRates hn T)

theorem physical_optimal (ht : 0 < T) :
    IsGreatest (physicalRates hn T) (lowValue (inclusion hn T) 1) := by
  rw [same_rates hn ht]
  exact domain_optimal hn ht

theorem gap_value (ht : 0 < T) : physicalGap hn T = lowValue (inclusion hn T) 1 :=
  (physical_optimal hn ht).csSup_eq

theorem physical_poincare (ht : 0 < T) :
    0 ≤ physicalGap hn T ∧
    (∀ f : Full n → ℝ, testClass f →
      physicalGap hn T * physicalVariance hn T f ≤ physicalEnergy hn T f) ∧
    (∀ s, physicalGap hn T < s → ∃ f : Full n → ℝ, testClass f ∧
      physicalEnergy hn T f < s * physicalVariance hn T f) := by
  rw [gap_value hn ht]
  have h := physical_optimal hn ht
  refine ⟨level_nonneg (second_available hn ht),h.1,?_⟩
  intro s hs
  by_contra! hc
  exact (not_le.mpr hs) (h.2 (show s ∈ physicalRates hn T from hc))

theorem rates_asymptotic {δ b r : ℝ → ℝ}
    (hE : ∀ᶠ T : ℝ in 𝓝[>] 0, ∃ ht : 0 < T, Nonempty (Estimates hn ht (r T) (δ T) (b T)))
    (hd : Tendsto δ (𝓝[>] 0) (𝓝 0))
    (hb : Tendsto (fun T => b T * (n * conductanceScale hn T)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun T => physicalGap hn T /
      (n * (geometricAlpha hn * T ^ (-(3:ℝ)/2) * Real.exp (-(1:ℝ)/(4*T)))))
      (𝓝[>] 0) (𝓝 1) := by
  refine (tested_rate hn (j := fun _ => 1) hE (Eventually.of_forall fun _ =>
    ⟨le_rfl,show 1 < n by omega⟩) hd hb).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T hT
  rw [gap_value hn (show 0 < T from hT)]
  rfl

end Roots
end MaxwellNetwork
