import PulseOscillation

/-! A global weak Poincaré inequality for the original energy and the original variance. The error can be made arbitrarily small at a specified logarithmic cost. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


theorem pulse_weak_family (hn : 3 ≤ n) {u : ℝ} (hu : 1/4 < u) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, ∀ f, testClass f → ∀ B, pulseOsc f B → ∀ b : ℝ, 1 ≤ b →
      physicalVariance hn T f ≤ b^64 * (exp (u/T)*physicalEnergy hn T f) +
         exp (-(pulseRadius T*b)^2) * B^2 := by
  filter_upwards [self_mem_nhdsWithin,pulse_global hn hu,pulseError_bound hn] with T ht h he
  have ht' : 0 < T := ht
  intro f hf B hB b hb
  refine (h f hf b hb).trans (add_le_add le_rfl ?_)
  refine (mul_le_mul_of_nonneg_left (pulse_lost_osc hn ht' hf hB) (by positivity)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (he _ (one_le_mul_of_one_le_of_one_le
    (pulseRadius_large ht') hb)) (sq_nonneg _)

def weakRates (hn : 3 ≤ n) (T a : ℝ) : Set ℝ :=
  {s | ∀ f, testClass f → ∀ B, pulseOsc f B →
    s * (physicalVariance hn T f - a * B^2) ≤ physicalEnergy hn T f}

def weakGap (hn : 3 ≤ n) (T a : ℝ) := sSup (weakRates hn T a)

theorem weak_closed (hn : 3 ≤ n) (T a : ℝ) : IsClosed (weakRates hn T a) := by
  unfold weakRates
  simp_rw [Set.setOf_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_le (continuous_id.mul continuous_const) continuous_const

theorem weak_lower (hn : 3 ≤ n) {u : ℝ} (hu : 1/4 < u) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, exp (-u/T) ∈ weakRates hn T (pulseError T) := by
  filter_upwards [pulse_weak_family hn hu] with T h
  intro f hf B hB
  have hh := h f hf B hB 1 le_rfl
  rw [one_pow,one_mul,mul_one,← pulseError_eq] at hh
  rw [neg_div,exp_neg,inv_mul_le_iff₀ (exp_pos _)]
  exact sub_le_iff_le_add.mpr hh

theorem pulse_trial_osc (ρ : ℝ) (i : Fin n) :
    pulseOsc (truncated ρ i 1) 1 := by
  have h (z : State n) : 0 ≤ truncated ρ i 1 z.val ∧ truncated ρ i 1 z.val ≤ 1 := by
    obtain ⟨ha,hb⟩ := plateau_range ρ i z.val
    have hc : 0 ≤ cutoff 1 z.val := (spatialBump n).nonneg
    have hd : cutoff 1 z.val ≤ 1 := (spatialBump n).le_one
    exact ⟨mul_nonneg ha hc,mul_le_one₀ hb hc hd⟩
  intro x y
  rw [abs_le]
  constructor <;> linarith [h x,h y]

theorem pulseError_zero :
    Tendsto pulseError (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · exact fun a ha => Eventually.of_forall fun _ => ha.trans (exp_pos _)
  intro b hb
  obtain ⟨c,hc,hb'⟩ := exists_between hb
  filter_upwards [pulse_radius_grows (|log c|+1)] with T hT
  rw [pulseError_eq]
  refine lt_of_le_of_lt ?_ hb'
  rw [← Real.le_log_iff_exp_le hc]
  nlinarith [neg_le_abs (log c),abs_nonneg (log c)]

end Roots
end MaxwellNetwork
