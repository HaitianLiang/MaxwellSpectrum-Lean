import PulseMean

/-! An interior Poincaré estimate with a free center, valid for arbitrary test functions, including those supported arbitrarily far away. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


theorem pulse_anchor (hn : 3 ≤ n) {u : ℝ} (hu : 1/4 < u) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, ∀ f, testClass f → ∃ c : ℝ,
      pulseMass hn T 1 f c ≤ exp (u/T)*physicalEnergy hn T f := by
  obtain ⟨v,hv,hv'⟩ := exists_between (lt_min hu (by norm_num : (1:ℝ)/4 < 1/2))
  have hv₁ := hv'.trans_le (min_le_left _ _)
  have hv₂ := hv'.trans_le (min_le_right _ _)
  let ε := (u-v)/2
  have he : 0 < ε := by unfold ε; linarith
  obtain ⟨C,hC,h⟩ := pulse_inner_energy hn
  filter_upwards [pulse_cut_integral hn,pulse_annulus hn,pulse_ring_radial hn he,
    short_time_speed (n := n) (by norm_num : (0:ℝ)<1/2),pulse_fixed_support hn hv 2,
    exp_dominate (4*C) (show v + -(1/2) < 0 by linarith),
    exp_dominate (4+4*C) (show v+ε < u by unfold ε; linarith)] with T hI hA hR ht hP h₁ h₂
  intro f hf
  obtain ⟨c,hc⟩ := pulse_cut_mean hn ht.1 hI hf
  refine ⟨c,?_⟩
  have hE : 0 ≤ physicalEnergy hn T f := sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have hM := pulseMass_nn hn T 1 f c
  have hh := hA f hf c 2 1 (exp (ε/T)*physicalEnergy hn T f)
    (by linarith [(driftScale_bounds ht.1 ht.2.1).2]) (by positivity)
    (by rw [ENNReal.ofReal_mul (exp_pos _).le]; exact hR f hf)
  have hp := hP (pulseInner f c) (pulse_inner_test hf c)
    (fun z hz => by rw [pulseInner,pulse_cut_zero hz,zero_mul])
  rw [neg_div,exp_neg,inv_mul_le_iff₀ (exp_pos _)] at hp
  have hb := (hc.trans hp).trans (mul_le_mul_of_nonneg_left ((h T ht.1 f c hf).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hh hC))) (exp_pos _).le)
  rw [add_div,exp_add,zero_div,exp_zero] at h₁
  rw [add_div,exp_add] at h₂
  have h₃ := le_mul_of_one_le_left hE (one_le_exp (div_nonneg he.le ht.1.le))
  linarith only [hb,mul_le_mul_of_nonneg_right h₁ hM,mul_le_mul_of_nonneg_right h₂ hE,
    mul_le_mul_of_nonneg_left h₃ (exp_pos (v/T)).le]

end Roots
end MaxwellNetwork
