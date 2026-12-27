import PulseMask

/-! The horizontal energy of the cut test is bounded by the original energy and the mass in a fixed annulus. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


theorem pulse_mask_energy (hn : 3 ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 0 < T → ∀ f, testClass f →
      physicalEnergy hn T (pulseMask f) ≤ 2*physicalEnergy hn T f + C*pulseRingMass hn T f := by
  obtain ⟨C,hC⟩ := cutoff_bound hn
  refine ⟨∑ _ : Dir n, 2*C^2, sum_nonneg fun _ _ => by positivity,?_⟩
  intro T ht f hf
  let μ := maxwellMeasure hn T
  let F := (pulseRing n).indicator (fun z => (f z.val)^2)
  have hi : Integrable (fun z : State n => (f z.val)^2) μ :=
    (entry_mem hn ht hf none).integrable_sq
  have hF : Integrable F μ := hi.indicator (pulseRing_meas n)
  have he : (∫ z, F z ∂μ) = pulseRingMass hn T f := integral_indicator (pulseRing_meas n)
  rw [physicalEnergy,physicalEnergy,mul_sum,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun u _ => ?_
  let g := fun z => (component hn f z (some u))^2
  let h := fun z => (component hn (pulseMask f) z (some u))^2
  have hg : Integrable g μ := (entry_mem hn ht hf (some u)).integrable_sq
  have hh : Integrable h μ := (entry_mem hn ht (pulse_mask_test hf) (some u)).integrable_sq
  change (∫ z, h z ∂μ) ≤ 2 * (∫ z, g z ∂μ) + (2*C^2)*pulseRingMass hn T f
  rw [← he,← integral_const_mul,← integral_const_mul,← integral_add
    (hg.const_mul _) (hF.const_mul _)]
  exact integral_mono hh ((hg.const_mul _).add (hF.const_mul _)) fun z =>
    pulse_mask_square hn hf z u (hC 1 (by norm_num) z _)

def pulseExteriorTest (f : Full n → ℝ) := ∀ z, ‖z.2‖ < 1 → f z = 0

def ExteriorDirichlet (hn : 3 ≤ n) (T v : ℝ) :=
  ∀ f : Full n → ℝ, testClass f → pulseExteriorTest f →
    secondMoment hn T f ≤ exp (v/T)*physicalEnergy hn T f

theorem pulse_outer_cost (hn : 3 ≤ n) {v ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in 𝓝[>] 0, ExteriorDirichlet hn T v →
      ∀ f, testClass f → pulseOuter hn T f ≤
        C * exp ((v-1/2)/T) * secondMoment hn T f +
        C * exp ((v+ε)/T) * physicalEnergy hn T f := by
  obtain ⟨C,hC,h⟩ := pulse_mask_energy hn
  refine ⟨2+2*C,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,pulse_ring_mass hn he,pulse_radius_grows 1] with T ht ha hb
  intro hD f hf
  have ht' : 0 < T := ht
  have h₁ := hD (pulseMask f) (pulse_mask_test hf) (fun _ hz => pulse_mask_zero f hz)
  have h₂ := (pulse_mask_mass hn ht' (by linarith) hf).trans h₁
  have h₃ := (h T ht' f hf).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (ha f hf) hC))
  refine (h₂.trans (mul_le_mul_of_nonneg_left h₃ (exp_pos _).le)).trans ?_
  have hm : 0 ≤ secondMoment hn T f := integral_nonneg fun _ => sq_nonneg _
  have hE : 0 ≤ physicalEnergy hn T f := sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  rw [sub_eq_add_neg,add_div,add_div,exp_add,exp_add]
  have hu := le_mul_of_one_le_left hE (one_le_exp (div_nonneg he.le ht'.le))
  linarith only [mul_le_mul_of_nonneg_left hu (exp_pos (v/T)).le,
    show 0 ≤ exp (v/T) * exp (-(1/2)/T) * secondMoment hn T f by positivity]

end Roots
end MaxwellNetwork
