import PulseLocal

/-! Closure of a disjunction on the complete graph domain and the resulting uniform Rayleigh alternative. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


theorem pulse_local_domain (hn : 3 ≤ n) {r : ℝ} (hr : 0 < r) (hs : r ≤ 1/4) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ T : ℝ in 𝓝[>] 0, ∀ (ht : 0 < T) (x : formDomain hn T),
      pulseTight hn T x →
        ‖inclusion hn T x‖^2 - ‖scoreMap hn ht r x.val‖^2 ≤
          exp (-ε/T)*‖inclusion hn T x‖^2 + exp ((1/4-ε)/T)*energy (inclusion hn T) x := by
  obtain ⟨ε,he,h⟩ := pulse_local_real hn hr hs
  refine ⟨ε,he,?_⟩
  filter_upwards [h] with T hT
  intro ht x hx
  let A (v : Jet hn T) := exp (-(1/8)/T) * ‖valueMap hn T v‖^2
  let B (v : Jet hn T) := ‖pulseMap hn T (valueMap hn T v)‖^2
  let P (v : Jet hn T) := ‖valueMap hn T v‖^2 - ‖scoreMap hn ht r v‖^2
  let Q (v : Jet hn T) := exp (-ε/T)*‖valueMap hn T v‖^2 + exp ((1/4-ε)/T)*jetCost hn v
  have hA : Continuous A := by unfold A; fun_prop
  have hB : Continuous B := by unfold B; fun_prop
  have hP : Continuous P := by unfold P; fun_prop
  have hQ : Continuous Q := by have := cost_continuous hn T; unfold Q; fun_prop
  have hu : coreSet hn T ⊆ {v | A v ≤ B v} ∪ {v | P v ≤ Q v} := by
    rintro v ⟨f,hf,hv⟩
    change A v ≤ B v ∨ P v ≤ Q v
    refine or_iff_not_imp_left.mpr fun hv' => ?_
    unfold A B at hv'
    unfold P Q
    rw [moment_eq hn hv,pulseOuter_eq hn hv,not_le] at hv'
    rw [moment_eq hn hv,scores_eq hn ht r hv,test_energy hn hv]
    exact hT f hf hv'
  have hx' : x.val ∈ closure (coreSet hn T) := by rw [← jet_closure]; exact x.property.1
  have he' : A x.val ≤ B x.val ∨ P x.val ≤ Q x.val :=
    closure_minimal hu ((isClosed_le hA hB).union (isClosed_le hP hQ)) hx'
  rw [energy_formula]
  exact he'.resolve_left (not_le.mpr hx)

theorem pulse_centered (hn : 3 ≤ n) {r u : ℝ} (hr : 0 < r) (hs : r ≤ 1/4) (hu : 1/4 < u) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, ∀ (ht : 0 < T) (x : formDomain hn T),
      total n (scoreMap hn ht r x.val) = 0 → pulseTight hn T x →
        exp (-u/T) * ‖inclusion hn T x‖^2 ≤ energy (inclusion hn T) x := by
  obtain ⟨δ,hd,h⟩ := pulse_local_domain hn hr hs
  obtain ⟨v,hv,hv'⟩ := exists_between (show 1/4 < min u (1/4+δ) from lt_min hu (by linarith))
  have ha := absorb_exp (n/2) (by positivity) hv (hv'.trans_le (min_le_left _ _))
    (hv'.trans_le (min_le_right _ _))
  filter_upwards [h,ha,discounted_centered hn hr hs hv] with T hL hA hC
  exact fun ht x hx hq => hA _ _ _ (sq_nonneg _) (energy_positive hn T x)
    (hL ht x hq) (hC ht x hx)

theorem pulse_fast (hn : 3 ≤ n) {r : ℝ} (hr : 0 < r) (hs : r ≤ 1/4) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ T : ℝ in 𝓝[>] 0, ∀ (ht : 0 < T) (x : formDomain hn T),
      scoreMap hn ht r x.val = 0 → pulseTight hn T x →
        exp (-(1/4-δ)/T) * ‖inclusion hn T x‖^2 ≤ energy (inclusion hn T) x := by
  obtain ⟨ε,he,h⟩ := pulse_local_domain hn hr hs
  have h₁ := halfpower_decay 0 (neg_lt_zero.mpr he)
  simp only [pow_zero,div_one] at h₁
  refine ⟨ε/2,half_pos he,?_⟩
  filter_upwards [h,h₁.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    exp_dominate 2 (show -(1/4-ε/2) < -(1/4-ε) by linarith)] with T hL hT ha
  intro ht x hx hq
  have hl := hL ht x hq
  rw [hx,norm_zero,zero_pow (by decide : 2 ≠ 0),sub_zero] at hl
  conv_rhs at ha => rw [neg_div,exp_neg,← one_div]
  rw [le_div_iff₀ (exp_pos _)] at ha
  apply le_of_mul_le_mul_left _ (exp_pos ((1/4-ε)/T))
  linarith only [hl,mul_le_mul_of_nonneg_right (show exp (-ε/T) ≤ 1/2 from hT)
    (sq_nonneg ‖inclusion hn T x‖),mul_le_mul_of_nonneg_right ha (sq_nonneg ‖inclusion hn T x‖)]

end Roots
end MaxwellNetwork
