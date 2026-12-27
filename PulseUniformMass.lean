import PulseBeyond

/-! Uniform control of the local L² mass of arbitrary smooth tests, after a single common shift. The centering constant is independent of the radius. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


theorem pulse_mass_window (hn : 3 ≤ n) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, ∀ f, testClass f → ∀ c b : ℝ, 1 ≤ b →
      pulseMass hn T (pulseRadius T*b) f c ≤
        2 * pulseMass hn T 1 f c + 4 * (b^64 * (exp ((1/8)/T) * physicalEnergy hn T f)) := by
  have hx := halfpower_decay 0 (by norm_num : -(1/2:ℝ)<0)
  simp only [pow_zero,div_one] at hx
  filter_upwards [pulse_annulus hn,pulse_beyond hn,
    short_time_speed (n := n) (by norm_num : (0:ℝ)<1/2),
    hx.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/4))] with T hA hB ht he
  intro f hf c b hb
  let R := pulseRadius T*b
  have hp := (driftScale_bounds ht.1 ht.2.1).2
  have hR : 0 ≤ R := mul_nonneg (zero_le_one.trans (pulseRadius_large ht.1)) (zero_le_one.trans hb)
  have hs : driftScale T*R ≤ R := mul_le_of_le_one_left hR (by linarith)
  have hE : 0 ≤ physicalEnergy hn T f := sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have hh := hA f hf c R R _ hs (by positivity) ((pulseChange_le hn T R f).trans (hB f hf b hb))
  have hm := pulseMass_nn hn T R f c
  change exp (-(1/2)/T) ≤ 1/4 at he
  change pulseMass hn T R f c ≤ _
  linarith only [hh,pulse_mass_split hn ht.1 hf c R,mul_le_mul_of_nonneg_right he hm]

theorem pulse_mass_global (hn : 3 ≤ n) {u : ℝ} (hu : 1/4 < u) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, ∀ f, testClass f → ∃ c : ℝ, ∀ b : ℝ, 1 ≤ b →
      pulseMass hn T (pulseRadius T*b) f c ≤
        b^64 * (exp (u/T) * physicalEnergy hn T f) := by
  obtain ⟨v,hv,hv'⟩ := exists_between hu
  filter_upwards [self_mem_nhdsWithin,pulse_anchor hn hv,pulse_mass_window hn,
    exp_dominate 6 hv'] with T ht hA hM h
  have ht' : 0 < T := ht
  intro f hf
  obtain ⟨c,hc⟩ := hA f hf
  refine ⟨c,fun b hb => (hM f hf c b hb).trans ?_⟩
  have hE : 0 ≤ physicalEnergy hn T f := sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have h₁ := hc.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hb (n := 64)))
  have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (div_le_div_of_nonneg_right (show 1/8 ≤ v by linarith) ht'.le)) hE)
    (show 0 ≤ b^64 by positivity)
  have h₃ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h hE)
    (show 0 ≤ b^64 by positivity)
  linarith only [h₁,h₂,h₃]

theorem pulse_exterior_mass (hn : 3 ≤ n) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, ∀ f, testClass f → pulseExteriorTest f → ∀ b : ℝ, 1 ≤ b →
      pulseMass hn T (pulseRadius T*b) f 0 ≤
        4 * (b^64 * (exp ((1/8)/T) * physicalEnergy hn T f)) := by
  filter_upwards [pulse_mass_window hn] with T h
  intro f hf hz b hb
  have he : pulseMass hn T 1 f 0 = 0 := by
    rw [pulseMass]
    exact setIntegral_eq_zero_of_forall_eq_zero fun z hx => by
      rw [hz z.val (pulseBall_mem.mp hx),sub_zero,zero_pow (by decide : 2 ≠ 0)]
  simpa only [he,mul_zero,zero_add] using h f hf 0 b hb

end Roots
end MaxwellNetwork
