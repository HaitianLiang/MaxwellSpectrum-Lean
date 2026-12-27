import PulseBoundary

/-! The exterior Rayleigh criterion for localization and its spectral consequences. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


theorem exterior_dirichlet_iff_radial (hn : 3 ≤ n) :
    (∃ v : ℝ, v < 1/4 ∧ ∀ᶠ T : ℝ in 𝓝[>] 0, ExteriorDirichlet hn T v) ↔
    (∃ δ : ℝ, 0 < δ ∧ ∀ᶠ T : ℝ in 𝓝[>] 0, RadialControl hn T δ) := by
  constructor
  · rintro ⟨v,hv,h⟩
    exact (exterior_iff_radial hn).mp (pulse_from_dirichlet hn hv h)
  rintro ⟨δ,hd,h⟩
  exact pulse_to_dirichlet hn hd h

theorem exterior_dirichlet_iff_localizes (hn : 3 ≤ n) {r : ℝ} (hr : 0 < r) (hs : r ≤ 1/4) :
    (∃ v : ℝ, v < 1/4 ∧ ∀ᶠ T : ℝ in 𝓝[>] 0, ExteriorDirichlet hn T v) ↔
    (∃ δ : ℝ, 0 < δ ∧ ∀ᶠ T : ℝ in 𝓝[>] 0, Localizes hn T r δ) :=
  (exterior_dirichlet_iff_radial hn).trans (radial_iff_localizes hn hr hs)

theorem dirichlet_to_spectrum (hn : 3 ≤ n)
    (h : ∃ v : ℝ, v < 1/4 ∧ ∀ᶠ T : ℝ in 𝓝[>] 0, ExteriorDirichlet hn T v) :
    (∀ᶠ T : ℝ in 𝓝[>] 0, 0 < physicalGap hn T ∧
      (∀ j : Fin n, 0 < j.val → lowValue (inclusion hn T) j.val = physicalGap hn T) ∧
      Module.finrank ℝ (weakSpace (inclusion hn T) (physicalGap hn T)) = n - 1) ∧
    Tendsto (fun T => T * log (physicalGap hn T)) (𝓝[>] 0) (𝓝 (-(1/4))) ∧
    ∀ j : ℝ → ℕ, (∀ᶠ T : ℝ in 𝓝[>] 0, 0 < j T ∧ j T < n) →
      Tendsto (fun T => T * log (lowValue (inclusion hn T) (j T))) (𝓝[>] 0) (𝓝 (-(1/4))) :=
  radial_to_spectrum hn ((exterior_dirichlet_iff_radial hn).mp h)

end Roots
end MaxwellNetwork
