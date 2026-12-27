import PulseExtension

/-! The exterior condition for a single exponent bounds the full spectral gap from below at every slightly larger exponent up to 1/2. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


theorem pulse_outer_domain (hn : 3 ≤ n) {v ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in 𝓝[>] 0, ExteriorDirichlet hn T v →
      ∀ x : formDomain hn T, ‖pulseMap hn T (inclusion hn T x)‖^2 ≤
        C * exp ((v-1/2)/T) * ‖inclusion hn T x‖^2 +
        C * exp ((v+ε)/T) * energy (inclusion hn T) x := by
  obtain ⟨C,hC,h⟩ := pulse_outer_cost hn (v := v) he
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with T hT
  intro hD x
  rw [energy_formula]
  refine extend_test hn (a := fun v => ‖pulseMap hn T (valueMap hn T v)‖^2)
    (b := fun z => C * exp ((v-1/2)/T) * ‖valueMap hn T z‖^2 +
      C * exp ((v+ε)/T) * jetCost hn z)
    (by fun_prop) (by have := cost_continuous hn T; fun_prop) ?_ x
  rintro z ⟨f,hf,hz⟩
  dsimp only
  rw [pulseOuter_eq hn hz,moment_eq hn hz,test_energy hn hz]
  exact hT hD f hf

theorem pulse_dirichlet_lower (hn : 3 ≤ n) {u v : ℝ} (hu : 1/4 < u)
    (hv : v < u) (hs : v < 1/2) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, ExteriorDirichlet hn T v → exp (-u/T) ≤ physicalGap hn T := by
  let b := min (u-v) (1/2-v)/4
  have hb : 0 < b := div_pos (lt_min (sub_pos.mpr hv) (sub_pos.mpr hs)) (by norm_num)
  have hb₁ : v-1/2 < -b := by unfold b; linarith [min_le_right (u-v) (1/2-v)]
  have hb₂ : v+b + -u < -b := by unfold b; linarith [min_le_left (u-v) (1/2-v)]
  obtain ⟨C,hC,h⟩ := pulse_outer_domain hn (v := v) hb
  filter_upwards [self_mem_nhdsWithin,h,pulse_flex_centered hn (by norm_num : (0:ℝ)<1/4) le_rfl hb hu,
    exp_dominate (4*C) hb₁, exp_dominate (4*C) hb₂] with T ht hD hc h₁ h₂
  have ht' : 0 < T := ht
  intro he
  rw [gap_value hn ht']
  apply (domain_optimal hn ht').2
  intro x
  obtain ⟨y,hy,hE,hm⟩ := center_on_wells hn ht' (by norm_num : (0:ℝ)<1/4) x
  rw [← hE]
  refine (mul_le_mul_of_nonneg_left hm (exp_pos _).le).trans ?_
  by_contra! hq
  have hp : 0 < ‖inclusion hn T y‖^2 :=
    pos_of_mul_pos_right ((energy_positive hn T y).trans_lt hq) (exp_pos _).le
  apply (not_le.mpr hq) (hc ht' y hy ?_)
  refine (hD he y).trans_lt ?_
  rw [add_div,exp_add] at h₂
  linarith only [mul_le_mul_of_nonneg_right h₁ hp.le,mul_le_mul_of_nonneg_right h₂ hp.le,
    mul_le_mul_of_nonneg_left hq.le (show 0 ≤ C * exp ((v+b)/T) by positivity),
    mul_pos (exp_pos (-b/T)) hp]

end Roots
end MaxwellNetwork
