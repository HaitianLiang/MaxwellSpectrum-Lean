import PulseScaleCost

/-! Absorption of the weighted Fisher and radial flux bounds. This file contains scalar inequalities only. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


theorem pulse_fisher_absorb {t C I M E : ℝ} (ht : 0 < t) (hu : t ≤ 1)
    (hc : 0 ≤ C) (hi : 0 ≤ I) (hm : 0 ≤ M) (he : 0 ≤ E)
    (h : I ≤ C/t^5*M + √I * √(8*(E+M))) :
    (M+I)*t^5 ≤ (2*C+9)*(M+E) := by
  have ha : 2*(√I * √(8*(E+M))) ≤ I+8*(E+M) := by
    nlinarith only [sq_nonneg (√I-√(8*(E+M))),sq_sqrt hi,sq_sqrt (show 0 ≤ 8*(E+M) by positivity)]
  have h₁ : M+I ≤ 2*(C/t^5*M) + 9*(M+E) := by linarith
  have h₂ : C/t^5*M*t^5 = C*M := by field_simp
  linarith only [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ t^5 by positivity),h₂,
    mul_le_mul_of_nonneg_left (show t^5 ≤ 1 from pow_le_one₀ ht.le hu)
      (show 0 ≤ M+E by positivity),mul_nonneg hc he]

def pulseExitCost (C : ℝ) := 1+2*C*(2*C+9)

theorem pulse_exit_absorb {t C I M E : ℝ} (ht : 0 < t) (hu : t ≤ 1)
    (hc : 0 ≤ C) (hi : 0 ≤ I) (hm : 0 ≤ M) (he : 0 ≤ E)
    (hI : I ≤ C/t^5*M + √I * √(8*(E+M)))
    (hD : M^2 ≤ C*t^2*E*(M+I)) :
    M*t^3 ≤ pulseExitCost C * E := by
  have hh := pulse_fisher_absorb ht hu hc hi hm he hI
  have ha : 1 ≤ pulseExitCost C := le_add_of_nonneg_right (by positivity)
  by_cases hx : M ≤ E
  · exact (mul_le_of_le_one_right hm (pow_le_one₀ ht.le hu)).trans
      (hx.trans (le_mul_of_one_le_left he ha))
  have hp : 0 < M := he.trans_lt (not_le.mp hx)
  have h₁ := hh.trans (mul_le_mul_of_nonneg_left (show M+E ≤ 2*M by linarith) (by positivity))
  apply le_of_mul_le_mul_left _ (show 0 < M*t^2 by positivity)
  unfold pulseExitCost
  linarith only [mul_le_mul_of_nonneg_right hD (show 0 ≤ t^5 by positivity),
    mul_le_mul_of_nonneg_left h₁ (show 0 ≤ C*t^2*E by positivity),
    show 0 ≤ M*t^2*E by positivity]

theorem pulse_polynomial_exit (hn : 3 ≤ n) {K : ℝ}
    (h : ∀ᶠ T : ℝ in 𝓝[>] 0, ∀ f, testClass f → pulseExteriorTest f →
      secondMoment hn T f * (T/2)^3 ≤ K * physicalEnergy hn T f) {v : ℝ} (hv : 0 < v) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, ExteriorDirichlet hn T v := by
  have he := (halfpower_decay 3 (neg_lt_zero.mpr hv)).const_mul K
  rw [mul_zero] at he
  filter_upwards [self_mem_nhdsWithin,h,he.eventually (ge_mem_nhds zero_lt_one)] with T ht hT hK
  have ht' : 0 < T := ht
  intro f hf hz
  have hE : 0 ≤ physicalEnergy hn T f := sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  change K*(exp (-v/T)/(T/2)^3) ≤ 1 at hK
  rw [neg_div,exp_neg,← mul_div_assoc,div_le_iff₀ (by positivity),one_mul,
    ← div_eq_mul_inv,div_le_iff₀ (exp_pos _)] at hK
  apply le_of_mul_le_mul_right _ (show 0 < (T/2)^3 by positivity)
  exact (hT f hf hz).trans ((mul_le_mul_of_nonneg_right hK hE).trans_eq (by ring))

end Roots
end MaxwellNetwork
