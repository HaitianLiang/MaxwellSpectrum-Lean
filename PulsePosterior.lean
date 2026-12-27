import PulseEnvelope

/-! Uniform posterior exponential moment for all spatial positions and all windings, with a quadratic budget. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


def pulseBudget (n : ℕ) (t : ℝ) (q : Space n) :=
  pulseCost n t q + (n:ℝ)*(2/(pulseSlope n*t)) + (n:ℝ)*pulseConst

theorem pulseBudget_nn (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t) (q : Space n) :
    0 ≤ pulseBudget n t q := by
  have hp := pulseSlope_pos hn
  have hc := pulseConst_pos
  have ha := rate_positive hn
  have hb : 0 ≤ inverseBound 1 1 :=
    add_nonneg (bound_pos zero_lt_one _ _).le (tsum_nonneg fun k => (seq_pos zero_lt_one 1 k).le)
  unfold pulseBudget pulseCost totalExpense
  positivity

theorem pulse_posterior (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t) (hs : speed n t ≤ 1)
    (y d : Coord n) (q : Space n) :
    (∫⁻ w, ENNReal.ofReal (exp (pulseSum hn t y d w q)) * pinWeight hn t y d w q ∂batch n) ≤
      ENNReal.ofReal (exp (pulseBudget n t q)) * profile hn t y d q := by
  have h := lintegral_mono_ae ((pinned_good hn ht y d).mono fun w hw =>
    pulse_envelope hn ht y d w hw q)
  rw [lintegral_const_mul _ (pulseMajor_meas hn t y d)] at h
  refine (h.trans (mul_le_mul_left' (pulseMajor_int hn ht hs y d) _)).trans
    (le_trans ?_ (mul_le_mul_left' (pulse_floor hn ht hs y d q) _))
  rw [mul_left_comm (ENNReal.ofReal (exp _)) (prefloor n t),mul_assoc (prefloor n t)]
  apply mul_le_mul_left'
  have hp := pulseSlope_pos hn
  have he (x : ℝ) : x ≤ exp x := by linarith [add_one_le_exp x]
  rw [← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,
    show pulseBudget n t q + -pulseCost n t q =
      n*(2/(pulseSlope n*t))+n*pulseConst by unfold pulseBudget; ring,
    exp_add,Real.exp_nat_mul,← ENNReal.ofReal_mul (show 0 ≤ pulsePrice n t by unfold pulsePrice; positivity)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul (pow_le_pow_left₀ (by positivity) (he _) _)
    (he _) (mul_nonneg (Nat.cast_nonneg _) pulseConst_pos.le) (by positivity))

def pulseGood (hn : 3 ≤ n) (t : ℝ) (y d : Coord n) (q : Space n) (L : ℝ) :=
  {w | pulseSum hn t y d w q ≤ L}

theorem pulse_tail (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t) (hs : speed n t ≤ 1)
    (y d : Coord n) (q : Space n) (s : ℝ) :
    (∫⁻ w, (pulseGood hn t y d q (pulseBudget n t q+s))ᶜ.indicator
        (fun v => pinWeight hn t y d v q) w ∂batch n) ≤
      ENNReal.ofReal (exp (-s)) * profile hn t y d q := by
  let K := pulseBudget n t q
  have h := mul_le_mul_left' (pulse_posterior hn ht hs y d q) (ENNReal.ofReal (exp (-(K+s))))
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← mul_assoc,
    ← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,show -(K+s)+pulseBudget n t q = -s by unfold K; ring] at h
  refine le_trans (lintegral_mono fun w => ?_) h
  unfold K at *
  by_cases hw : w ∈ pulseGood hn t y d q (pulseBudget n t q+s)
  · simp only [indicator_of_not_mem (show w ∉ (pulseGood hn t y d q (pulseBudget n t q+s))ᶜ from fun h' => h' hw)]
    exact bot_le
  simp only [indicator_of_mem (mem_compl hw),← mul_assoc,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
  have hw' : pulseBudget n t q+s < pulseSum hn t y d w q := not_le.mp hw
  apply le_mul_of_one_le_left'
  rw [ENNReal.one_le_ofReal,one_le_exp_iff]
  linarith

end Roots
end MaxwellNetwork
