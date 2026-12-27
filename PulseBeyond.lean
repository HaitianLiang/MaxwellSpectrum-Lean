import PulseAnchor

/-! Quantify all radii by their ratio to the first exponential window. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity

theorem pulse_beyond (hn : 3 ≤ n) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, ∀ f : Full n → ℝ, testClass f → ∀ b : ℝ, 1 ≤ b →
      pulseRadial hn T (pulseRadius T*b) f ≤
        ENNReal.ofReal (b^64 * (exp ((1/8)/T) * physicalEnergy hn T f)) := by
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
  intro f hf b hb'
  have hb₀ : 0 < b := by linarith
  have hh := mul_le_mul_left' (h (a/b) (by positivity)
    ((div_le_self ha.le hb').trans hs) f hf) (ENNReal.ofReal b ^ 64)
  rw [← mul_assoc,← mul_pow,← ENNReal.ofReal_mul hb₀.le,mul_div_cancel₀ _ hb₀.ne',
    show 1/(a/b) = pulseRadius T*b by rw [← hr]; field_simp,← mul_assoc,pulseToll,div_self (half_pos ht').ne',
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
  rw [ENNReal.ofReal_mul (show 0 ≤ b^64 by positivity),ENNReal.ofReal_pow hb₀.le,
    ENNReal.ofReal_mul (exp_pos _).le]
  refine drift_cancel_le hp (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
    (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)) (hh.trans
      ((mul_le_mul_left' (mul_le_mul_right' h' _) _).trans (le_of_eq ?_)))
  unfold driftVolume
  ac_rfl

end Roots
end MaxwellNetwork
