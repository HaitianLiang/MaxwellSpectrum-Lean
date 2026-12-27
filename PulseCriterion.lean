import PulseEscape

/-! The remaining global condition concerns only the exterior L² mass of the original smooth tests. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


def ExteriorControl (hn : 3 ≤ n) (T δ : ℝ) :=
  ∀ f, testClass f → ENNReal.ofReal (pulseOuter hn T f) ≤ windAllowance hn T δ f

theorem pulse_compare (hn : 3 ≤ n) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, ∀ f, testClass f →
      (ENNReal.ofReal (pulseOuter hn T f) ≤ windAllowance hn T δ f →
        driftRadial hn T f ≤ windAllowance hn T (min δ (1/8)/2) f) ∧
      (driftRadial hn T f ≤ windAllowance hn T δ f →
        ENNReal.ofReal (pulseOuter hn T f) ≤ windAllowance hn T (min δ (1/8)/2) f) := by
  have hp := lt_min hd (by norm_num : (0:ℝ) < 1/8)
  have h := wind_absorb_both hn (show (5:ℝ≥0∞)<⊤ by norm_num) (show (0:ℝ≥0∞) < 1 by simp)
    (by simp) 0 (half_lt_self hp)
  simp only [pow_zero,one_mul] at h
  filter_upwards [self_mem_nhdsWithin,pulse_split hn,h] with T ht hS hT
  intro f hf
  obtain ⟨ha,hb⟩ := hS f hf
  have h₁ := wind_allowance_mono hn (show 0 < T from ht) (min_le_left δ (1/8)) f
  have h₂ := wind_allowance_mono hn (show 0 < T from ht) (min_le_right δ (1/8)) f
  constructor
  · intro hu
    refine ha.trans (le_trans (add_le_add (mul_le_mul_left' (hu.trans h₁) _) (mul_le_mul_left' h₂ _))
      (le_trans (le_of_eq ?_) (hT f)))
    ring
  intro hu
  refine hb.trans (le_trans (add_le_add (mul_le_mul_left' (hu.trans h₁) _) (mul_le_mul_left' h₂ _))
    (le_trans ?_ (hT f)))
  rw [← add_mul]
  exact mul_le_mul_right' (by norm_num) _

theorem exterior_iff_radial (hn : 3 ≤ n) :
    (∃ δ : ℝ, 0 < δ ∧ ∀ᶠ T : ℝ in 𝓝[>] 0, ExteriorControl hn T δ) ↔
    (∃ δ : ℝ, 0 < δ ∧ ∀ᶠ T : ℝ in 𝓝[>] 0, RadialControl hn T δ) := by
  constructor
  · rintro ⟨δ,hd,h⟩
    refine ⟨_,half_pos (lt_min hd (by norm_num : (0:ℝ)<1/8)),?_⟩
    filter_upwards [h,pulse_compare hn hd] with T ht hc
    exact fun f hf => (hc f hf).1 (ht f hf)
  rintro ⟨δ,hd,h⟩
  refine ⟨_,half_pos (lt_min hd (by norm_num : (0:ℝ)<1/8)),?_⟩
  filter_upwards [h,pulse_compare hn hd] with T ht hc
  exact fun f hf => (hc f hf).2 (ht f hf)

theorem exterior_iff_localizes (hn : 3 ≤ n) {r : ℝ} (hr : 0 < r) (hs : r ≤ 1/4) :
    (∃ δ : ℝ, 0 < δ ∧ ∀ᶠ T : ℝ in 𝓝[>] 0, ExteriorControl hn T δ) ↔
    (∃ δ : ℝ, 0 < δ ∧ ∀ᶠ T : ℝ in 𝓝[>] 0, Localizes hn T r δ) :=
  (exterior_iff_radial hn).trans (radial_iff_localizes hn hr hs)

theorem exterior_to_spectrum (hn : 3 ≤ n)
    (h : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ T : ℝ in 𝓝[>] 0, ExteriorControl hn T δ) :
    (∀ᶠ T : ℝ in 𝓝[>] 0, 0 < physicalGap hn T ∧
      (∀ j : Fin n, 0 < j.val → lowValue (inclusion hn T) j.val = physicalGap hn T) ∧
      Module.finrank ℝ (weakSpace (inclusion hn T) (physicalGap hn T)) = n - 1) ∧
    Tendsto (fun T => T * log (physicalGap hn T)) (𝓝[>] 0) (𝓝 (-(1/4))) ∧
    ∀ j : ℝ → ℕ, (∀ᶠ T : ℝ in 𝓝[>] 0, 0 < j T ∧ j T < n) →
      Tendsto (fun T => T * log (lowValue (inclusion hn T) (j T))) (𝓝[>] 0) (𝓝 (-(1/4))) :=
  radial_to_spectrum hn ((exterior_iff_radial hn).mp h)

end Roots
end MaxwellNetwork
