import PulsePolynomial

/-! An unconditional interior estimate on balls of exponentially growing radius, at a cost strictly below the spectral barrier. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


def pulseRadius (T : ℝ) := exp ((1/1024)/T)

theorem pulseRadius_large {T : ℝ} (ht : 0 < T) : 1 ≤ pulseRadius T :=
  one_le_exp (by positivity)

def pulseFixed (n : ℕ) := 4 * pulseUnit n * ENNReal.ofReal (exp 1)
theorem pulseFixed_finite (n : ℕ) : pulseFixed n < ⊤ :=
  ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) (pulseUnit_finite n)) ENNReal.ofReal_lt_top

theorem pulse_interior (hn : 3 ≤ n) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, ∀ f : Full n → ℝ, testClass f →
      pulseRadial hn T (pulseRadius T) f ≤
        ENNReal.ofReal (exp ((1/8)/T)) * ENNReal.ofReal (physicalEnergy hn T f) := by
  have hb := wind_absorb (pulseFixed_finite n)
    (show (0:ℝ≥0∞) < 1 by simp) (by simp) (2*spatialDim n) (by norm_num : (0:ℝ) < 1/16)
  have hx := halfpower_decay 1 (by norm_num : -((1:ℝ)/1024) < 0)
  filter_upwards [self_mem_nhdsWithin,pulse_polynomial hn,hb,
    hx.eventually (ge_mem_nhds zero_lt_one)] with T ht h h' h₁
  have ht' : 0 < T := ht
  let a := exp (-(1/1024)/T)
  have ha : 0 < a := exp_pos _
  have hs : a ≤ T/2 := by
    change a / (T/2)^1 ≤ 1 at h₁
    rwa [pow_one,div_le_iff₀ (half_pos ht'),one_mul] at h₁
  have hr : 1/a = pulseRadius T := by unfold pulseRadius a; rw [neg_div,exp_neg,one_div,inv_inv]
  intro f hf
  have hh := h a ha hs f hf
  rw [hr,← mul_assoc,pulseToll,div_self (half_pos ht').ne',
    ← mul_assoc (pulseUnit n),← mul_assoc (4:ℝ≥0∞),← mul_assoc (4:ℝ≥0∞)] at hh
  rw [one_mul,zero_div,exp_zero,ENNReal.ofReal_one,mul_one] at h'
  have he : ENNReal.ofReal (exp ((1/16)/T)) =
      ENNReal.ofReal a ^ 64 * ENNReal.ofReal (exp ((1/8)/T)) := by
    rw [← ENNReal.ofReal_pow ha.le,← ENNReal.ofReal_mul (by positivity)]
    unfold a
    rw [← Real.exp_nat_mul,← Real.exp_add]
    congr 2
    push_cast
    ring
  rw [he] at h'
  have hp : 0 < ENNReal.ofReal a ^ 64 * driftVolume n T :=
    pos_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (ENNReal.ofReal_pos.mpr ha).ne')
      (pow_ne_zero _ (ENNReal.ofReal_pos.mpr (half_pos ht')).ne'))
  refine drift_cancel_le hp (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
    (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)) (hh.trans
      ((mul_le_mul_right' h' _).trans (le_of_eq ?_)))
  unfold driftVolume
  ac_rfl

end Roots
end MaxwellNetwork
