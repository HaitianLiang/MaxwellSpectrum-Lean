import WindCriterion

/-! Exact scope of the transfer from spatial oscillation to the full slow spectrum and multiplicity. No eigenfunction or compactness input is required. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


theorem spatial_to_spectrum (hn : 3 ≤ n)
    (h : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ T : ℝ in 𝓝[>] 0, SpatialOscillation hn T δ) :
    (∀ᶠ T : ℝ in 𝓝[>] 0, 0 < physicalGap hn T ∧
      (∀ j : Fin n, 0 < j.val → lowValue (inclusion hn T) j.val = physicalGap hn T) ∧
      Module.finrank ℝ (weakSpace (inclusion hn T) (physicalGap hn T)) = n - 1) ∧
    Tendsto (fun T => T * log (physicalGap hn T)) (𝓝[>] 0) (𝓝 (-(1/4))) ∧
    ∀ j : ℝ → ℕ, (∀ᶠ T : ℝ in 𝓝[>] 0, 0 < j T ∧ j T < n) →
      Tendsto (fun T => T * log (lowValue (inclusion hn T) (j T))) (𝓝[>] 0) (𝓝 (-(1/4))) := by
  obtain ⟨r,hr,hs,hw⟩ := choose_box hn (by norm_num : (0:ℝ) < 1/4)
  have hw' : n*r^2 < 1/32 := by linarith
  obtain ⟨δ,hd,hl⟩ := (spatial_iff_localizes hn hr hs).mp h
  refine ⟨?_,(localized_log hn hr hs hd hl).2,
    fun _ => localized_spectrum_log hn hr hs hw' hd hl⟩
  filter_upwards [localized_multiplicity hn hr hs hw' hd hl] with T he
  exact ⟨he.1,he.2.1,he.2.2.1⟩

theorem angular_positive_log (hn : 3 ≤ n) :
    (∀ᶠ T : ℝ in 𝓝[>] 0, 0 < angularGap hn T) ∧
    Tendsto (fun T => T * log (angularGap hn T)) (𝓝[>] 0) (𝓝 (-(1/4))) :=
  ⟨angularGap_positive hn,angularGap_log hn⟩

end Roots
end MaxwellNetwork
