import PulseEnergy

/-! The restricted exterior problem and the original localization condition are equivalent up to reducing the positive margin in the exponent. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


theorem pulse_from_dirichlet (hn : 3 ≤ n) {v : ℝ} (hv : v < 1/4)
    (h : ∀ᶠ T : ℝ in 𝓝[>] 0, ExteriorDirichlet hn T v) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ T : ℝ in 𝓝[>] 0, ExteriorControl hn T δ := by
  let δ := (1/4-v)/3
  have hd : 0 < δ := by unfold δ; linarith
  obtain ⟨C,_,hC⟩ := pulse_outer_cost hn (v := v) hd
  refine ⟨δ,hd,?_⟩
  filter_upwards [h,hC,exp_dominate C (show v-1/2 < -δ by unfold δ; linarith),
    exp_dominate C (show v+δ < 1/4-δ by unfold δ; linarith)] with T hT ha hb hc
  intro f hf
  have hm : 0 ≤ secondMoment hn T f := integral_nonneg fun _ => sq_nonneg _
  have hE : 0 ≤ physicalEnergy hn T f := sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  rw [windAllowance,← ENNReal.ofReal_mul (exp_pos _).le,
    ← ENNReal.ofReal_mul (exp_pos _).le,← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal ((ha hT f hf).trans (add_le_add
    (mul_le_mul_of_nonneg_right hb hm) (mul_le_mul_of_nonneg_right hc hE)))

theorem pulse_exterior_test_mass (hn : 3 ≤ n) {T : ℝ} (ht : 0 < T)
    {f : Full n → ℝ} (hf : testClass f) (hz : pulseExteriorTest f) :
    ENNReal.ofReal (secondMoment hn T f) ≤ 2 * driftRadial hn T f +
      2 * (∫⁻ z in exterior n 1, ENNReal.ofReal ((f (shrinkPoint (driftScale T) z.val))^2)
        ∂maxwellMeasure hn T) := by
  let F (z : State n) := f z.val
  let G (z : State n) := f (shrinkPoint (driftScale T) z.val)
  let μ := maxwellMeasure hn T
  have hF : Measurable F := (full_test_meas hn hf).comp measurable_subtype_coe
  have hG : Measurable G := ((full_test_meas hn hf).comp (pulse_shrink_meas _)).comp measurable_subtype_coe
  have hi : Integrable (fun z : State n => (f z.val)^2) μ := (entry_mem hn ht hf none).integrable_sq
  have h := lintegral_mono (μ := μ.restrict (exterior n 1)) fun z => wind_triangle (F z) (G z) 0
  simp only [sub_zero] at h
  rw [lintegral_add_left (measurable_const.mul (((hF.sub hG).pow_const (2:ℕ)).ennreal_ofReal)),
    lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞) ≠ ⊤),
    lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞) ≠ ⊤)] at h
  rw [secondMoment,ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)]
  refine le_trans ?_ (h.trans (add_le_add (mul_le_mul_left' (setLIntegral_le_lintegral _ _) _) le_rfl))
  rw [← lintegral_indicator (exterior_meas n 1)]
  apply lintegral_mono
  intro z
  by_cases he : z ∈ exterior n 1
  · simp [he,F]
  simp [he,hz z.val (not_le.mp he)]

theorem pulse_to_dirichlet (hn : 3 ≤ n) {δ : ℝ} (hd : 0 < δ)
    (h : ∀ᶠ T : ℝ in 𝓝[>] 0, RadialControl hn T δ) :
    ∃ v : ℝ, v < 1/4 ∧ ∀ᶠ T : ℝ in 𝓝[>] 0, ExteriorDirichlet hn T v := by
  let a := min δ (1/2)
  have ha : 0 < a := lt_min hd (by norm_num)
  have hx := halfpower_decay 0 (neg_lt_zero.mpr ha)
  simp only [pow_zero,div_one] at hx
  refine ⟨1/4-a/2,by linarith,?_⟩
  filter_upwards [self_mem_nhdsWithin,h,pulse_contract_small hn,
    hx.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/8)),
    exp_dominate 4 (show 1/4-a < 1/4-a/2 by linarith)] with T ht hT hc hu he
  intro f hf hz
  have ht' : 0 < T := ht
  have hm : 0 ≤ secondMoment hn T f := integral_nonneg fun _ => sq_nonneg _
  have hE : 0 ≤ physicalEnergy hn T f := sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have h₁ := (hT f hf).trans (wind_allowance_mono hn ht' (min_le_left δ (1/2)) f)
  have h₂ := (hc f hf).trans (mul_le_mul_right' (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr
    (div_le_div_of_nonneg_right (neg_le_neg (show a ≤ 1/2 from min_le_right _ _)) ht'.le))) _)
  have hh := (pulse_exterior_test_mass hn ht' hf hz).trans
    (add_le_add (mul_le_mul_left' h₁ _) (mul_le_mul_left' h₂ _))
  unfold windAllowance at hh
  rw [← ENNReal.ofReal_ofNat (n := 2),← ENNReal.ofReal_mul (exp_pos _).le,
    ← ENNReal.ofReal_mul (exp_pos _).le,← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_le_ofReal_iff (by positivity)] at hh
  change secondMoment hn T f ≤ exp ((1/4-a/2)/T) * physicalEnergy hn T f
  unfold a at *
  linarith only [hh,mul_le_mul_of_nonneg_right (show exp (-(min δ (1/2))/T) ≤ 1/8 from hu) hm,
    mul_le_mul_of_nonneg_right he hE]

end Roots
end MaxwellNetwork
