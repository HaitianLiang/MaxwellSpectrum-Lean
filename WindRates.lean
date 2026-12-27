import WindPoincare

/-! Variational rates for the angular marginal. The factor two converts two independent samples into the usual variance. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


def windRates (hn : 3 ≤ n) (T : ℝ) : Set ℝ :=
  {l | 0 ≤ l ∧ ∀ f, WindSmooth f →
    ENNReal.ofReal l * windOsc hn T f ≤ 2 * windEnergy hn T f}

def angularGap (hn : 3 ≤ n) (T : ℝ) := sSup (windRates hn T)

theorem wind_zero (hn : 3 ≤ n) (T : ℝ) : 0 ∈ windRates hn T :=
  ⟨le_rfl,fun _ _ => by simp⟩

theorem wind_cheap (hn : 3 ≤ n) {u : ℝ} (hu : 1/4 < u) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, exp (-u/T) ∈ windRates hn T := by
  let C := (windConstant n).toReal
  have h := (halfpower_decay (2*n) (show -u+1/4 < 0 by linarith)).const_mul C
  rw [mul_zero] at h
  filter_upwards [short_time_speed (n := n) zero_lt_one,
    h.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 2))] with T hT hc
  obtain ⟨ht,hs,hv⟩ := hT
  change C * (exp ((-u+1/4)/T) / (T/2)^(2*n)) ≤ 2 at hc
  rw [← mul_div_assoc,div_le_iff₀ (by positivity),add_div,Real.exp_add,
    show (1/4:ℝ)/T = 1/(4*T) by ring] at hc
  have hc' := ENNReal.ofReal_le_ofReal hc
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal (windConstant_finite hn).ne,
    ENNReal.ofReal_mul (exp_pos _).le,ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat,
    ENNReal.ofReal_pow (half_pos ht).le] at hc'
  refine ⟨(exp_pos _).le,fun f hf => ?_⟩
  let a := ENNReal.ofReal (T/2) ^ (2*n)
  have ha : a⁻¹ * a = 1 := ENNReal.inv_mul_cancel
    (pow_ne_zero _ (ENNReal.ofReal_pos.mpr (half_pos ht)).ne')
    (ENNReal.pow_lt_top ENNReal.ofReal_lt_top).ne
  have hh : a * (ENNReal.ofReal (exp (-u/T)) * windOsc hn T f) ≤ a * (2 * windEnergy hn T f) := by
    rw [mul_left_comm]
    refine (mul_le_mul_left' (angular_poincare hn ht hs hv hf) _).trans ?_
    refine le_trans (le_of_eq ?_) ((mul_le_mul_right' hc' (windEnergy hn T f)).trans (le_of_eq ?_))
    · simp only [mul_assoc]; rw [mul_left_comm]
    · unfold a; rw [mul_assoc,mul_left_comm]
  simpa only [← mul_assoc,ha,one_mul] using mul_le_mul_left' hh a⁻¹

end Roots
end MaxwellNetwork
