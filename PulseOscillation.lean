import PulsePrecise

/-! Bound the remaining variance by the squared oscillation times a doubly exponentially small weight. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


def pulseOsc (f : Full n → ℝ) (B : ℝ) :=
  ∀ x y : State n, |f x.val - f y.val| ≤ B

theorem pulse_has_osc (hn : 3 ≤ n) {f : Full n → ℝ} (hf : testClass f) :
    ∃ B : ℝ, pulseOsc f B := by
  obtain ⟨C,h⟩ := entry_bound hn hf none
  refine ⟨C+C,fun x y => (abs_sub _ _).trans ?_⟩
  simp only [← Real.norm_eq_abs]
  exact add_le_add (h x) (h y)

theorem pulse_lost_osc (hn : 3 ≤ n) {T R B : ℝ} (ht : 0 < T) {f : Full n → ℝ}
    (hf : testClass f) (hB : pulseOsc f B) :
    pulseLost hn T R f ≤ (maxwellMeasure hn T).real (exterior n R) * B^2 := by
  haveI := maxwell_probability hn ht
  let μ := maxwellMeasure hn T
  have hi : Integrable (fun z : State n => f z.val) μ :=
    (entry_mem hn ht hf none).integrable (by norm_num)
  have h (x : State n) : |f x.val - pulseMean hn T f| ≤ B := by
    have ha := (integrable_const (f x.val)).sub hi
    have hu := (norm_integral_le_integral_norm (fun z : State n => f x.val - f z.val) (μ := μ)).trans
      (integral_mono ha.norm (integrable_const B) (fun z => by
        simp only [Pi.sub_apply,Real.norm_eq_abs]; exact hB x z))
    rw [integral_sub (integrable_const _) hi,integral_const,integral_const,
      show μ.real Set.univ = 1 by simp,one_smul,one_smul,Real.norm_eq_abs] at hu
    exact hu
  refine (integral_mono (pulseMass_int hn ht hf (pulseMean hn T f)).restrict
    (integrable_const (μ := μ.restrict (exterior n R)) (B^2))
    (fun z => sq_le_sq.mpr ((h z).trans (le_abs_self _)))).trans_eq ?_
  rw [setIntegral_const,smul_eq_mul]

def pulseError (T : ℝ) := exp (-exp ((1/512)/T))

theorem pulseError_eq (T : ℝ) : pulseError T = exp (-(pulseRadius T)^2) := by
  unfold pulseError pulseRadius
  rw [sq,← exp_add,← add_div]
  norm_num

theorem pulseError_bound (hn : 3 ≤ n) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, ∀ R : ℝ, 1 ≤ R →
      (1+exp (-1/T)) * (maxwellMeasure hn T).real (exterior n R) ≤
        exp (-R^2) := by
  filter_upwards [short_time_speed (n := n) (by norm_num : (0:ℝ)<1/2),
    exp_dominate (2*spatialFactor n) (by norm_num : -(1/2:ℝ)<0)] with T ht h
  intro R ha
  have ht' := ht.1
  have hb := spatial_tail hn ht' (zero_le_one.trans ha)
  have hc : exp (-1/T) ≤ 1 := exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by norm_num) ht'.le)
  refine (mul_le_mul (show 1+exp (-1/T) ≤ 2 by linarith) hb measureReal_nonneg (by norm_num)).trans ?_
  rw [zero_div,exp_zero] at h
  have hd : -(3/2)*R^2/T ≤ -(1/2)/T + -(R)^2 := by
    rw [div_le_iff₀ ht',add_mul,div_mul_cancel₀ _ ht'.ne']
    nlinarith [mul_le_mul_of_nonneg_right (show T ≤ 1 by linarith [ht.2.1]) (sq_nonneg (R))]
  have he := mul_le_mul_of_nonneg_right (exp_le_exp.mpr hd)
    (show 0 ≤ 2*spatialFactor n by unfold spatialFactor; positivity)
  rw [exp_add] at he
  linarith only [he,mul_le_mul_of_nonneg_right h (exp_pos (-(R)^2)).le]

theorem pulseError_small (hn : 3 ≤ n) :
    ∀ᶠ T : ℝ in 𝓝[>] 0,
      (1+exp (-1/T)) * (maxwellMeasure hn T).real (exterior n (pulseRadius T)) ≤
        pulseError T := by
  filter_upwards [self_mem_nhdsWithin,pulseError_bound hn] with T ht h
  rw [pulseError_eq]
  exact h _ (pulseRadius_large ht)

end Roots
end MaxwellNetwork
