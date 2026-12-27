import PulseOutside

/-! Two-sided comparison between radial error and exterior mass, with no hypothesis on the position of the support. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


open Metric

theorem pulse_interior_eq (hn : 3 ≤ n) (T : ℝ) (f : Full n → ℝ) :
    pulseRadial hn T (pulseRadius T) f =
      ∫⁻ z in (exterior n (pulseRadius T))ᶜ,
        ENNReal.ofReal ((f z.val - f (shrinkPoint (driftScale T) z.val))^2) ∂maxwellMeasure hn T := by
  rw [← lintegral_indicator (exterior_meas _ _).compl]
  refine lintegral_congr fun z => ?_
  have he : z ∈ (exterior n (pulseRadius T))ᶜ ↔ z.val ∈ driftRegion n (pulseRadius T) := by
    simp [exterior,driftRegion]
  by_cases hz : z ∈ (exterior n (pulseRadius T))ᶜ
  · simp [hz,he.mp hz,pulseDiff,shrinkPoint]
  simp [hz,mt he.mpr hz]

theorem pulse_split (hn : 3 ≤ n) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, ∀ f : Full n → ℝ, testClass f →
      (driftRadial hn T f ≤ 2*ENNReal.ofReal (pulseOuter hn T f) + 3*windAllowance hn T (1/8) f) ∧
      (ENNReal.ofReal (pulseOuter hn T f) ≤ 2*driftRadial hn T f + 2*windAllowance hn T (1/8) f) := by
  filter_upwards [self_mem_nhdsWithin,pulse_contract_small hn,pulse_interior hn] with T ht hc hi
  intro f hf
  have ht' : 0 < T := ht
  let A := windAllowance hn T (1/8) f
  let F (z : State n) := f z.val
  let G (z : State n) := f (shrinkPoint (driftScale T) z.val)
  let S := exterior n (pulseRadius T)
  let μ := maxwellMeasure hn T
  have hF : Measurable F := (full_test_meas hn hf).comp measurable_subtype_coe
  have hG : Measurable G := ((full_test_meas hn hf).comp (pulse_shrink_meas _)).comp measurable_subtype_coe
  have hD : Measurable (fun z => ENNReal.ofReal ((F z-G z)^2)) :=
    ((hF.sub hG).pow_const (2:ℕ)).ennreal_ofReal
  have hg : (∫⁻ z in S, ENNReal.ofReal ((G z)^2) ∂μ) ≤ A :=
    (lintegral_mono' (Measure.restrict_mono (show S ⊆ exterior n 1 from fun _ hz =>
      (pulseRadius_large ht').trans hz) le_rfl) le_rfl).trans ((hc f hf).trans ((mul_le_mul_right' (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by norm_num : -((1:ℝ)/2) ≤ -(1/8)) ht'.le))) _).trans le_self_add))
  have hu : pulseRadial hn T (pulseRadius T) f ≤ A := by
    have h := hi f hf
    unfold A windAllowance
    rw [show (1:ℝ)/4-1/8 = 1/8 by norm_num]
    exact h.trans le_add_self
  rw [pulse_outer_ofReal hn ht' hf]
  constructor
  · rw [pulse_interior_eq] at hu
    have h := lintegral_mono (μ := μ.restrict S) fun z => wind_triangle (F z) 0 (G z)
    simp only [sub_zero,zero_sub,neg_sq] at h
    rw [lintegral_add_left (measurable_const.mul ((hF.pow_const (2:ℕ)).ennreal_ofReal)),
      lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞) ≠ ⊤),
      lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞) ≠ ⊤)] at h
    rw [driftRadial,← lintegral_add_compl _ (exterior_meas n (pulseRadius T))]
    exact (add_le_add (h.trans (add_le_add le_rfl (mul_le_mul_left' hg _))) hu).trans
      (le_of_eq (by unfold A F S μ; ring))
  have h := lintegral_mono (μ := μ.restrict S) fun z => wind_triangle (F z) (G z) 0
  simp only [sub_zero] at h
  rw [lintegral_add_left (measurable_const.mul hD),
    lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞) ≠ ⊤),
    lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞) ≠ ⊤)] at h
  exact h.trans (add_le_add (mul_le_mul_left' (setLIntegral_le_lintegral S _) _) (mul_le_mul_left' hg _))

end Roots
end MaxwellNetwork
