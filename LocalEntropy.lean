import EntropyEnvelope

/-! The exact local entropy production limit and a uniform bound for its difference quotients. -/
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

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (A : Wiener μ)
variable [IsProbabilityMeasure μ] {k : Pose → ℝ} {L : ℝ}

def defect (k : Pose → ℝ) (h : ℝ) (z : Pose) :=
  (run (pinned A) h (ent k) z - ent (run (pinned A) h k) z)/h

def remSample (k : Pose → ℝ) (h : ℝ) (z : Pose) (b : ℝ) (w : Ω × Point) :=
  remH (k (draw A (2*h) z w)) b / h

omit [IsProbabilityMeasure μ] in
theorem sample_meas (hk : Control k L) (h : ℝ) (z : Pose) (b : ℝ) :
    Measurable (remSample A k h z b) := by
  have hm := hk.smooth.continuous.measurable.comp (draw_meas A (2*h) z)
  unfold remSample remH
  exact (((hm.mul hm.log).sub_const _).sub (measurable_const.mul (hm.sub_const _))).div_const _

theorem sample_identity (hk : Control k L) {h : ℝ} (hh : 0 < h) (z : Pose) (b : ℝ) :
    defect A k h z = (∫ w, remSample A k h z b w ∂sampleLaw μ) -
      remH (run (pinned A) h k z) b / h := by
  let y := draw A (2*h) z
  have hi : Integrable (fun w => k (y w)) (sampleLaw μ) :=
    bounded_int (hk.smooth.continuous.measurable.comp (draw_meas A (2*h) z)) (fun w => (hk.jet _).val)
  have hj : Integrable (fun w => ent k (y w)) (sampleLaw μ) :=
    bounded_int (hk.ent_cont.measurable.comp (draw_meas A (2*h) z)) (fun w => hk.ent_bound _)
  have e : remSample A k h z b = fun w =>
      ((ent k (y w) - b*log b) - (log b+1)*(k (y w)-b))/h := rfl
  have h₁ : Integrable (fun w => ent k (y w)-b*log b) (sampleLaw μ) :=
    hj.sub (integrable_const _)
  have h₂ : Integrable (fun w => (log b+1)*(k (y w)-b)) (sampleLaw μ) :=
    (hi.sub (integrable_const b)).const_mul _
  rw [e,integral_div,integral_sub h₁ h₂,integral_sub hj (integrable_const _),
    integral_const_mul (log b+1),integral_sub hi (integrable_const b)]
  simp only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
  rw [defect,sample_run A hh z hk.ent_cont.measurable hk.ent_bound (by intro x; simp [ent,hk.per])]
  unfold ent remH
  rw [sample_run A hh z hk.smooth.continuous.measurable (fun x => (hk.jet x).val) hk.per]
  unfold y
  ring

theorem control_step (hk : Control k L) {h : ℝ} (hh : 0 < h) (z : Pose) :
    0 < run (pinned A) h k z := by
  haveI := flow_probability (pinned A) hh.le z
  have hi := bounded_int (ν := flow (pinned A) z h) hk.smooth.continuous.measurable
    (fun x => (hk.jet x).val)
  apply (integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun x => (hk.pos x).le) hi).mpr
  rw [show Function.support k = univ from eq_univ_of_forall fun x => (hk.pos x).ne',measure_univ]
  exact zero_lt_one

def envCost (L : ℝ) (w : Ω × Point) := 128*(1+√L)^4*envelope A w^4
theorem envCost_int (L : ℝ) : Integrable (envCost A L) (sampleLaw μ) :=
  (envelope_moment A 4).const_mul _

theorem defect_bound (hk : Control k L) {h : ℝ} (hh : 0 < h) (z : Pose) :
    ‖defect A k h z‖ ≤ ∫ w, envCost A L w ∂sampleLaw μ := by
  have hp := control_step A hk hh z
  have hn : 0 ≤ defect A k h z := by
    rw [sample_identity A hk hh z (run (pinned A) h k z),show remH (run (pinned A) h k z)
      (run (pinned A) h k z) = 0 by simp [remH],zero_div,sub_zero]
    exact integral_nonneg fun w => div_nonneg (remH_nn (hk.pos _) hp) hh.le
  rw [Real.norm_of_nonneg hn,sample_identity A hk hh z (cushion (k z) h)]
  have hb : 0 < cushion (k z) h := add_pos (hk.pos _) (mul_pos two_pos hh)
  exact (sub_le_self _ (div_nonneg (remH_nn hp hb) hh.le)).trans
    ((le_abs_self _).trans (norm_integral_le_of_norm_le (envCost_int A L) (rem_bound A hk z hh)))

theorem local_entropy (hk : Control k L) (z : Pose) :
    Tendsto (fun h => defect A k h z) (𝓝[>] 0) (𝓝 (k z*gamma (logData k z))) := by
  let D := fderiv ℝ k z
  let K := fun h => run (pinned A) h k z
  have hd := mean_inc A z (d₁ hk.smooth) (fun x => (hk.jet x).fst) (fun x => (hk.jet x).val) hk.per
  have hc : Tendsto K (𝓝[>] 0) (𝓝 (k z)) := by
    have hh := (hd.mul sigma_limit).add_const (k z)
    rw [zero_mul,zero_add] at hh
    refine hh.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h h'
    rw [div_mul_cancel₀ _ (sigma_pos h').ne',sub_add_cancel]
  have ht := cushion_limit (hk.pos z) hc hd
  rw [zero_pow (by norm_num : 2 ≠ 0),zero_div] at ht
  let g := fun h w => remSample A k h z (cushion (k z) h) w
  have hg : Tendsto (fun h => ∫ w, g h w ∂sampleLaw μ) (𝓝[>] 0)
      (𝓝 (∫ w, D (speed A 0 z.2.2 w)^2/k z ∂sampleLaw μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (envCost A L)
      (Eventually.of_forall fun h => (sample_meas A hk h z _).aestronglyMeasurable)
      ((show ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h from self_mem_nhdsWithin).mono fun h hh => rem_bound A hk z hh)
      (envCost_int A L) (Eventually.of_forall fun w => ?_)
    exact cushion_limit (hk.pos z) ((hk.smooth.continuous.tendsto _).comp (draw_limit A z w))
      (inc_limit A z w (d₁ hk.smooth z))
  have he := hg.sub ht
  rw [sub_zero,integral_div,(tangent_moments A z D).2.2.2] at he
  have e : (D (direction 0 z)^2+D (direction 1 z)^2)/k z = k z*gamma (logData k z) := by
    have hp := hk.pos z
    have h' := ((Real.hasDerivAt_log hp.ne').comp_hasFDerivAt z (d₁ hk.smooth z).hasFDerivAt).fderiv
    change fderiv ℝ (fun y => log (k y)) z = _ at h'
    simp only [gamma,logData,h',ContinuousLinearMap.smul_apply,smul_eq_mul,D]
    field_simp; ring
  rw [e] at he
  exact he.congr' ((show ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h from self_mem_nhdsWithin).mono fun h hh => (sample_identity A hk hh z _).symm)

end Regularity
end Sew
end Lift
end Vision
end BridgeSpectrum
