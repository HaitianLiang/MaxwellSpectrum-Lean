import PulseFlexible

/-! The flexible exterior alternative on the closed form domain. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity




theorem pulse_flex_domain (hn : 3 ≤ n) {r : ℝ} (hr : 0 < r) (hs : r ≤ 1/4) {b : ℝ} (hb₀ : 0 < b) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ T : ℝ in 𝓝[>] 0, ∀ (ht : 0 < T) (x : formDomain hn T),
      ‖pulseMap hn T (inclusion hn T x)‖^2 < exp (-b/T) * ‖inclusion hn T x‖^2 →
        ‖inclusion hn T x‖^2 - ‖scoreMap hn ht r x.val‖^2 ≤
          exp (-ε/T)*‖inclusion hn T x‖^2 + exp ((1/4-ε)/T)*energy (inclusion hn T) x := by
  obtain ⟨ε,he,h⟩ := pulse_flex_real hn hr hs hb₀
  refine ⟨ε,he,?_⟩
  filter_upwards [h] with T hT
  intro ht x hx
  let A (v : Jet hn T) := exp (-b/T) * ‖valueMap hn T v‖^2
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

theorem pulse_flex_centered (hn : 3 ≤ n) {r u : ℝ} (hr : 0 < r) (hs : r ≤ 1/4) {b : ℝ} (hb₀ : 0 < b) (hu : 1/4 < u) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, ∀ (ht : 0 < T) (x : formDomain hn T),
      total n (scoreMap hn ht r x.val) = 0 → ‖pulseMap hn T (inclusion hn T x)‖^2 < exp (-b/T) * ‖inclusion hn T x‖^2 →
        exp (-u/T) * ‖inclusion hn T x‖^2 ≤ energy (inclusion hn T) x := by
  obtain ⟨δ,hd,h⟩ := pulse_flex_domain hn hr hs hb₀
  obtain ⟨v,hv,hv'⟩ := exists_between (show 1/4 < min u (1/4+δ) from lt_min hu (by linarith))
  have ha := absorb_exp (n/2) (by positivity) hv (hv'.trans_le (min_le_left _ _))
    (hv'.trans_le (min_le_right _ _))
  filter_upwards [h,ha,discounted_centered hn hr hs hv] with T hL hA hC
  exact fun ht x hx hq => hA _ _ _ (sq_nonneg _) (energy_positive hn T x)
    (hL ht x hq) (hC ht x hx)

end Roots
end MaxwellNetwork
