import PulseWidths

/-! Uniform polynomial dependence on the inverse spatial scale, including all compactly supported tests at any fixed positive small time. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


theorem pulse_steps {a C : ℝ} (ha : 0 < a) (hu : a ≤ 1) (hc : a ≤ C) :
    ∃ N : ℕ, 0 < N ∧ 2/a/2 ≤ N*(C*a^15*a^15) ∧
      ENNReal.ofReal a ^ 64 * (N:ℝ≥0∞)^2 ≤ 4 := by
  let N := ⌈1/a^32⌉₊
  have hp : 0 < N := Nat.ceil_pos.mpr (by positivity)
  have hx : 1/a^32 ≤ N := Nat.le_ceil _
  refine ⟨N,hp,?_,?_⟩
  · refine (le_of_eq ?_).trans (mul_le_mul hx
      (show a*a^15*a^15 ≤ C*a^15*a^15 by gcongr) (by positivity) (by positivity))
    field_simp
    ring
  have h₁ : a^32 ≤ 1 := pow_le_one₀ ha.le hu
  have h₂ : (N:ℝ) < 1/a^32+1 := Nat.ceil_lt_add_one (by positivity)
  have h₃ : a^32 * (N:ℝ) ≤ 2 := by
    have h := mul_le_mul_of_nonneg_left h₂.le (show 0 ≤ a^32 by positivity)
    rw [mul_add,mul_one,mul_one_div_cancel (by positivity)] at h
    linarith
  have h₄ := ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) h₃ 2)
  rw [mul_pow,← pow_mul,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow ha.le,
    ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_natCast] at h₄
  norm_num at h₄
  exact h₄

theorem pulse_polynomial (hn : 3 ≤ n) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, ∀ a : ℝ, 0 < a → a ≤ T/2 →
      ∀ f : Full n → ℝ, testClass f →
        ENNReal.ofReal a ^ 64 * (driftVolume n T * pulseRadial hn T (1/a) f) ≤
          4 * (pulseUnit n * (pulseToll (T/2) * ENNReal.ofReal (physicalEnergy hn T f))) := by
  obtain ⟨C,hC,h⟩ := pulse_steering hn
  filter_upwards [short_time_speed (n := n) (by norm_num : (0:ℝ)<1/2),
    short_time_speed (n := n) hC,
    short_time_speed (n := n) (one_div_pos.mpr (pulseBound_pos hn)),
    short_time_speed (n := n) (div_pos (pulseSlope_pos hn) (by norm_num : (0:ℝ)<36))]
    with T hT h₁ h₂ h₃
  intro a ha hta f hf
  obtain ⟨ht,hu,hv⟩ := hT
  have hx := hta.trans hu
  have hh : a ≤ 1 := by linarith
  have hw := pulse_widths hn ha hta (by linarith)
    (by rw [mul_comm]; exact (le_div_iff₀ (pulseBound_pos hn)).mp (hta.trans h₂.2.1))
    (by rw [mul_comm]; exact (le_div_iff₀ (by norm_num : (0:ℝ)<36)).mp (hta.trans h₃.2.1))
  have hs : a^15 ≤ 1/2 := (pow_le_of_le_one ha.le hh (by norm_num : 15 ≠ 0)).trans hx
  obtain ⟨b,hb,hb',hl⟩ := h (a^15) (by positivity) hs
  obtain ⟨N,hN,hL,hN'⟩ := pulse_steps ha hh (hta.trans h₁.2.1)
  have hm := pulse_radial hn ht hw hv hs hu hb hb' (hl.trans ((pow_le_of_le_one ha.le hh (by norm_num : 15 ≠ 0)).trans hta)) hN hL hf
  rw [show 2/a/2=1/a by ring] at hm
  refine (mul_le_mul_left' hm _).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_right' hN' _

end Roots
end MaxwellNetwork
