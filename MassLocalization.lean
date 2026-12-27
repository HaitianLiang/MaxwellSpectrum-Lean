import MassCoercive

/-! A reduction of strict positivity and the logarithmic law of the physical gap to one localization estimate. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


theorem absorb_defect {M P E K c d A B s : ℝ} (hM : 0 ≤ M) (hE : 0 ≤ E)
    (hK : 0 ≤ K) (hc : 0 < c) (hd : c ≤ d) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : (K+1)*d*A ≤ c/2) (hb : (K+1)*d*B ≤ 1) (hs : 2*(K+1)*s ≤ c)
    (h₁ : M-P ≤ A*M+B*E) (h₂ : c*P ≤ K*(E+d*(M-P))) : s*M ≤ E := by
  have h : 0 ≤ c+K*d := add_nonneg hc.le (mul_nonneg hK (hc.le.trans hd))
  have h' : c+K*d ≤ (K+1)*d := by linarith
  have h₃ := (mul_le_mul_of_nonneg_right h' hA).trans ha
  have h₄ := (mul_le_mul_of_nonneg_right h' hB).trans hb
  apply le_of_mul_le_mul_left _ (show 0 < K+1 by positivity)
  linarith only [h₂,mul_le_mul_of_nonneg_left h₁ h,mul_le_mul_of_nonneg_right h₃ hM,
    mul_le_mul_of_nonneg_right h₄ hE,mul_le_mul_of_nonneg_right hs hM]

theorem exp_dominate (K : ℝ) {x y : ℝ} (h : x < y) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, K * exp (x/T) ≤ exp (y/T) := by
  have h₀ := (halfpower_decay 0 (sub_neg.mpr h)).const_mul K
  simp only [mul_zero,pow_zero,div_one] at h₀
  filter_upwards [h₀.eventually (ge_mem_nhds zero_lt_one)] with T ht
  change K * exp ((x-y)/T) ≤ 1 at ht
  rwa [sub_div,exp_sub,← mul_div_assoc,div_le_iff₀ (exp_pos _),one_mul] at ht

theorem absorb_exp (K : ℝ) (hK : 0 ≤ K) {v u δ : ℝ} (hv : 1/4 < v) (hu : v < u)
    (hd : v < 1/4+δ) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, ∀ M P E : ℝ, 0 ≤ M → 0 ≤ E →
      M-P ≤ exp (-δ/T)*M + exp ((1/4-δ)/T)*E →
      exp (-v/T)*P ≤ K*(E+discount T*(M-P)) → exp (-u/T)*M ≤ E := by
  filter_upwards [self_mem_nhdsWithin,exp_dominate (2*(K+1)) (show -(1/4)+ -δ < -v by linarith),
    exp_dominate (K+1) (show -(1/4)+(1/4-δ) < 0 by linarith),
    exp_dominate (2*(K+1)) (neg_lt_neg hu)] with T ht ha hb hs
  have ht' : 0 < T := ht
  intro M P E hM hE h₁ h₂
  refine absorb_defect hM hE hK (exp_pos _) (exp_le_exp.mpr
    (div_le_div_of_nonneg_right (neg_le_neg hv.le) ht'.le))
    (exp_pos _).le (exp_pos _).le ?_ ?_ hs h₁ h₂
  · rw [add_div,exp_add] at ha
    linarith
  rw [add_div,exp_add,zero_div,exp_zero] at hb
  linarith

variable (hn : 3 ≤ n) {δ r u : ℝ}

theorem localized_lower (hr : 0 < r) (hs : r ≤ 1/4) (hd : 0 < δ) (hu : 1/4 < u)
    (hl : ∀ᶠ T : ℝ in 𝓝[>] 0, Localizes hn T r δ) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, exp (-u/T) ≤ physicalGap hn T := by
  obtain ⟨v,hv,hv'⟩ := exists_between (show 1/4 < min u (1/4+δ) from lt_min hu (by linarith))
  have h := absorb_exp (n/2) (by positivity) hv (hv'.trans_le (min_le_left _ _))
    (hv'.trans_le (min_le_right _ _))
  filter_upwards [self_mem_nhdsWithin,hl,h,discounted_centered hn hr hs hv] with T ht hl' h' hc
  have ht' : 0 < T := ht
  rw [gap_value hn ht']
  apply (domain_optimal hn ht').2
  intro x
  obtain ⟨y,hy,he,hm⟩ := center_on_wells hn ht' hr x
  rw [← he]
  exact (mul_le_mul_of_nonneg_left hm (exp_pos _).le).trans
    (h' _ _ _ (sq_nonneg _) (energy_positive hn T y) (localizes_domain hn ht' hl' y) (hc ht' y hy))

theorem localized_log (hr : 0 < r) (hs : r ≤ 1/4) (hd : 0 < δ)
    (hl : ∀ᶠ T : ℝ in 𝓝[>] 0, Localizes hn T r δ) :
    (∀ᶠ T : ℝ in 𝓝[>] 0, 0 < physicalGap hn T) ∧
      Tendsto (fun T => T * log (physicalGap hn T)) (𝓝[>] 0) (𝓝 (-(1/4))) := by
  refine ⟨?_,barrier_log_law (fun _ hu => localized_lower hn hr hs hd hu hl)
    (fun _ hu => physical_exponential_upper hn hu)⟩
  filter_upwards [localized_lower hn hr hs hd (by norm_num : (1:ℝ)/4 < 1) hl] with T ht
  exact (exp_pos _).trans_le ht

end Roots
end MaxwellNetwork
