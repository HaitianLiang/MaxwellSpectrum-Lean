import PulseEuler

/-! After the unconditional radial lower bound, two horizontal integration estimates suffice. The hypotheses are stated for every smooth test, including functions not vanishing near the origin. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


def PulseHorizontal (hn : 3 ≤ n) (T C : ℝ) :=
  ∀ f, testClass f →
    let M := secondMoment hn T f
    let E := physicalEnergy hn T f
    let I := pulseFisher hn T f
    (I ≤ C/(T/2)^5*M + √I * √(8*(E+M))) ∧
    (pulseEuler hn T (pulseDiv f) ≤ C*√E*√(M+I))

theorem pulse_horizontal_integration (hn : 3 ≤ n) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ᶠ T : ℝ in 𝓝[>] 0, PulseHorizontal hn T C) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, PulseIntegration hn T (C+16*C^2) := by
  filter_upwards [self_mem_nhdsWithin,h,pulse_radial_lower hn] with T ht hh hr
  have ht' : 0 < T := ht
  intro f hf hz
  obtain ⟨hi,he⟩ := hh f hf
  have hm : 0 ≤ secondMoment hn T f := integral_nonneg fun _ => sq_nonneg _
  have hI := pulseFisher_nn hn T f
  have hE : 0 ≤ physicalEnergy hn T f := sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  constructor
  · exact hi.trans (add_le_add (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (by positivity)) hm) le_rfl)
  have hb := (hr f hf hz).trans (mul_le_mul_of_nonneg_left he (by positivity))
  have hx := pow_le_pow_left₀ hm hb 2
  rw [mul_pow,mul_pow (C*_ ) _,sq_sqrt (add_nonneg hm hI),mul_pow C,sq_sqrt hE] at hx
  linarith only [hx,show 0 ≤ C*(T/2)^2*physicalEnergy hn T f*(secondMoment hn T f+
    pulseFisher hn T f) by positivity]

theorem pulse_horizontal_to_spectrum (hn : 3 ≤ n)
    (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in 𝓝[>] 0, PulseHorizontal hn T C) :
    (∀ᶠ T : ℝ in 𝓝[>] 0, 0 < physicalGap hn T ∧
      (∀ j : Fin n, 0 < j.val → lowValue (inclusion hn T) j.val = physicalGap hn T) ∧
      Module.finrank ℝ (weakSpace (inclusion hn T) (physicalGap hn T)) = n - 1) ∧
    Tendsto (fun T => T * log (physicalGap hn T)) (𝓝[>] 0) (𝓝 (-(1/4))) ∧
    ∀ j : ℝ → ℕ, (∀ᶠ T : ℝ in 𝓝[>] 0, 0 < j T ∧ j T < n) →
      Tendsto (fun T => T * log (lowValue (inclusion hn T) (j T))) (𝓝[>] 0) (𝓝 (-(1/4))) := by
  obtain ⟨C,hc,hT⟩ := h
  exact pulse_fisher_to_spectrum hn
    ⟨C+16*C^2,by positivity,pulse_horizontal_integration hn hc hT⟩

end Roots
end MaxwellNetwork
