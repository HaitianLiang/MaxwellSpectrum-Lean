import FlowSteps

/-! Composition of expectations for the actual probability transition laws. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
open Pair.Rotating
namespace Sew
open scoped ENNReal
namespace Regularity
open Metric

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (B : PinnedGaussian μ)
    [IsProbabilityMeasure μ] (hB : BridgeLaw B) {s t : ℝ}

def run (t : ℝ) (f : Pose → ℝ) (z : Pose) := ∫ y, f y ∂flow B z t

theorem bounded_int {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν]
    {f : X → ℝ} {M : ℝ} (hf : Measurable f) (hb : ∀ y, ‖f y‖ ≤ M) : Integrable f ν :=
  (integrable_const M).mono' hf.aestronglyMeasurable (Eventually.of_forall hb)

include hB

theorem flow_test (ht : 0 < t) {f : Pose → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun y => ∫⁻ z, f z ∂flow B y t) := by
  haveI : SFinite base := by unfold base; infer_instance
  simp only [flow,if_neg ht.ne',lintegral_withDensity_eq_lintegral_mul _
    (transition_meas B _ _) hf,Pi.mul_apply]
  exact ((transition_joint B hB (mul_pos two_pos ht)).mul (hf.comp measurable_snd)).lintegral_prod_right'

omit [IsProbabilityMeasure μ] hB in
theorem fold_product {X : Type*} [MeasurableSpace X] (ν : Measure X) [SFinite ν]
    {a f : X → ℝ≥0∞} {b : X → X → ℝ≥0∞} (ha : Measurable a)
    (hb : Measurable (Function.uncurry b)) (hf : Measurable f) :
    (∫⁻ y, a y * ∫⁻ x, b y x * f x ∂ν ∂ν) = ∫⁻ x, (∫⁻ y, a y * b y x ∂ν) * f x ∂ν := by
  have hm : Measurable (fun p : X × X => a p.1*(b p.1 p.2*f p.2)) :=
    (ha.comp measurable_fst).mul (hb.mul (hf.comp measurable_snd))
  have h (y : X) : Measurable (fun x => b y x * f x) :=
    (hb.comp (measurable_const.prodMk measurable_id)).mul hf
  simp_rw [← lintegral_const_mul _ (h _)]
  rw [lintegral_lintegral_swap (f := fun y x => a y*(b y x*f x)) hm.aemeasurable]
  apply lintegral_congr
  intro x
  have hx : Measurable (fun y => a y*b y x) :=
    ha.mul (hb.comp (measurable_id.prodMk measurable_const))
  simp_rw [← mul_assoc,lintegral_mul_const _ hx]

theorem flow_test_compose (hs : 0 < s) (ht : 0 < t) (z : Pose)
    {f : Pose → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y, ∫⁻ x, f x ∂flow B y t ∂flow B z s) = ∫⁻ x, f x ∂flow B z (s+t) := by
  haveI : SFinite base := by unfold base; infer_instance
  have hm := flow_test B hB ht hf
  rw [show flow B z s = base.withDensity (transition B (2*s) z) by rw [flow,if_neg hs.ne'],lintegral_withDensity_eq_lintegral_mul _ (transition_meas B _ _) hm]
  simp only [flow,if_neg ht.ne',if_neg (add_pos hs ht).ne',
    lintegral_withDensity_eq_lintegral_mul _ (transition_meas B _ _) hf,Pi.mul_apply]
  rw [fold_product base (transition_meas B (2*s) z) (transition_joint B hB (mul_pos two_pos ht)) hf]
  simp only [chapman_kolmogorov B hB (mul_pos two_pos hs) (mul_pos two_pos ht),mul_add]

theorem run_meas (ht : 0 < t) {f : Pose → ℝ} {M : ℝ} (hf : Measurable f) (hb : ∀ y, ‖f y‖ ≤ M) :
    Measurable (run B t f) := by
  have e (z : Pose) := by
    haveI := flow_probability B ht.le z
    exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part
      (μ := flow B z t) (bounded_int hf hb)
  unfold run
  simp_rw [e]
  exact (flow_test B hB ht hf.ennreal_ofReal).ennreal_toReal.sub
    (flow_test B hB ht hf.neg.ennreal_ofReal).ennreal_toReal

theorem run_compose (hs : 0 < s) (ht : 0 < t) (z : Pose)
    {f : Pose → ℝ} {M : ℝ} (hf : Measurable f) (hb : ∀ y, ‖f y‖ ≤ M) :
    run B s (run B t f) z = run B (s+t) f z := by
  haveI := flow_probability B hs.le z
  haveI := flow_probability B (add_pos hs ht).le z
  have ht' := flow_probability B ht.le
  let g := fun y => f y + M
  have hg : Measurable g := hf.add_const _
  have hn (y : Pose) : 0 ≤ g y := by
    have h := hb y
    rw [norm_eq_abs] at h
    exact neg_le_iff_add_nonneg.mp (abs_le.mp h).1
  have H (y : Pose) : run B t g y = run B t f y + M := by
    haveI := ht' y
    simp [run,g,integral_add (bounded_int (ν := flow B y t) hf hb) (integrable_const M)]
  have H' (y : Pose) : ‖run B t f y‖ ≤ M := by
    haveI := ht' y
    exact (norm_integral_le_of_norm_le (integrable_const M) (Eventually.of_forall hb)).trans (by simp)
  have hi : Integrable (run B t f) (flow B z s) := bounded_int (run_meas B hB ht hf hb) H'
  have h₀ (y : Pose) : run B t g y = (∫⁻ x, ENNReal.ofReal (g x) ∂flow B y t).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hn) hg.aestronglyMeasurable
  have hr : run B s (run B t g) z = run B (s+t) g z := by
    have hm : Measurable (run B t g) := by
      simp_rw [funext h₀]; exact (flow_test B hB ht hg.ennreal_ofReal).ennreal_toReal
    rw [run, integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall (fun y => show 0 ≤ run B t g y from integral_nonneg hn))
      hm.aestronglyMeasurable,run,integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall hn) hg.aestronglyMeasurable,← flow_test_compose B hB hs ht z hg.ennreal_ofReal]
    congr 1
    apply lintegral_congr
    intro y
    haveI := ht' y
    rw [h₀,ENNReal.ofReal_toReal]
    exact ((bounded_int (ν := flow B y t) hf hb).add (integrable_const M)).lintegral_lt_top.ne
  rw [funext H,run,integral_add hi (integrable_const M),run] at hr
  simp only [g,integral_add (bounded_int (ν := flow B z (s+t)) hf hb) (integrable_const M),
    integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at hr
  exact add_right_cancel hr

end Regularity
end Sew
end Lift
end Vision
end BridgeSpectrum
