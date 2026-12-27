import ItoDisintegrate

/-! Continuity in total variation of the pointwise bridge version, including exceptional endpoint angles. -/
noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal
namespace BridgeSpectrum
namespace Vision
namespace Lift
namespace Sew
namespace SpatialIto

open Pair.Rotating Regularity

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  (A : Wiener μ) {s t : ℝ}

def rho (s t : ℝ) (z y x : Pose) :=
  (transition (pinned A) (s+t) z y).toReal⁻¹ * (via A s t z y x).toReal

omit [IsProbabilityMeasure μ] in
theorem rho_nonneg (s t : ℝ) (z y x : Pose) : 0 ≤ rho A s t z y x := by
  unfold rho; positivity

theorem rho_meas (s : ℝ) (ht : 0 < t) (z y : Pose) : Measurable (rho A s t z y) :=
  measurable_const.mul (via_meas A s ht z y).ennreal_toReal

theorem rho_integrable (hs : 0 < s) (ht : 0 < t) (z y : Pose) :
    Integrable (rho A s t z y) base := by
  have he : (∫⁻ x, via A s t z y x ∂base) ≠ ⊤ := by
    unfold via
    rw [chapman_kolmogorov _ (pinned_law A) hs ht]
    exact (transition_all _ (pinned_law A) (add_pos hs ht) z y).2.ne
  exact (integrable_toReal_of_lintegral_ne_top (via_meas A s ht z y).aemeasurable he).const_mul _

theorem rho_set (hs : 0 < s) (ht : 0 < t) (z y : Pose) {S : Set Pose} (hS : MeasurableSet S) :
    (conditional A s t z y).real S = ∫ x in S, rho A s t z y x ∂base := by
  have hf (x) : via A s t z y x < ⊤ := ENNReal.mul_lt_top
    (transition_all _ (pinned_law A) hs z x).2 (transition_all _ (pinned_law A) ht x y).2
  rw [measureReal_def,conditional,Measure.smul_apply,smul_eq_mul,withDensity_apply _ hS,
    ENNReal.toReal_mul,ENNReal.toReal_inv]
  unfold rho
  rw [integral_const_mul,integral_toReal (via_meas A s ht z y).aemeasurable
    (Eventually.of_forall hf)]

theorem rho_unit (hs : 0 < s) (ht : 0 < t) (z y : Pose) :
    (∫ x, rho A s t z y x ∂base) = 1 := by
  haveI := conditional_probability A hs ht z y
  simpa using (rho_set A hs ht z y MeasurableSet.univ).symm

theorem rho_cont (hs : 0 < s) (ht : 0 < t) (z x : Pose) :
    Continuous (fun y => rho A s t z y x) := by
  have h {r : ℝ} (hr : 0 < r) (p : Pose) : Continuous (fun y =>
      (transition (pinned A) r p y).toReal) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    exact (ENNReal.tendsto_toReal (transition_all _ (pinned_law A) hr p y).2.ne).comp
      ((transition_cont _ (pinned_law A) hr p).tendsto y)
  simp only [rho,via,ENNReal.toReal_mul]
  refine ((h (add_pos hs ht) z).inv₀ ?_).mul (continuous_const.mul (h ht x))
  intro y
  have he := transition_all _ (pinned_law A) (add_pos hs ht) z y
  exact (ENNReal.toReal_pos he.1.ne' he.2.ne).ne'

theorem rho_L1 (hs : 0 < s) (ht : 0 < t) (z b : Pose) :
    Tendsto (fun y => ∫ x, |rho A s t z y x - rho A s t z b x| ∂base) (𝓝 b) (𝓝 0) := by
  let R := rho A s t z
  let m := fun y x => min (R y x) (R b x)
  have hm (y) : Measurable (m y) := (rho_meas A s ht z y).min (rho_meas A s ht z b)
  have hb (y x) : ‖m y x‖ ≤ R b x := by
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ m y x from
      le_min (rho_nonneg _ _ _ _ _ _) (rho_nonneg _ _ _ _ _ _))]
    exact min_le_right _ _
  have hi (y) : Integrable (R y) base := rho_integrable A hs ht z y
  have hk (y) : Integrable (m y) base :=
    (hi b).mono' (hm y).aestronglyMeasurable (Eventually.of_forall (hb y))
  have hc : Tendsto (fun y => ∫ x, m y x ∂base) (𝓝 b) (𝓝 (∫ x, R b x ∂base)) := by
    refine tendsto_integral_filter_of_dominated_convergence (R b)
      (Eventually.of_forall fun y => (hm y).aestronglyMeasurable)
      (Eventually.of_forall fun y => Eventually.of_forall (hb y)) (hi b)
      (Eventually.of_forall fun x => ?_)
    have he : Continuous (fun y => m y x) := (rho_cont A hs ht z x).min continuous_const
    simpa only [m,min_self] using he.tendsto b
  have hu (y) : (∫ x, R y x ∂base) = 1 := rho_unit A hs ht z y
  rw [hu] at hc
  have hd := (tendsto_const_nhds (x := (2:ℝ))).sub (hc.const_mul 2)
  rw [mul_one,sub_self] at hd
  refine hd.congr fun y => ?_
  have he : (fun x => |R y x-R b x|) = fun x => R y x + R b x - 2*m y x := by
    funext x
    rcases le_total (R y x) (R b x) with h|h
    · simp only [m,min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · simp only [m,min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]; ring
  change 2 - 2*(∫ x, m y x ∂base) = ∫ x, |R y x-R b x| ∂base
  have hi' : Integrable (fun x => R y x + R b x) base := (hi y).add (hi b)
  rw [he,integral_sub hi' ((hk y).const_mul _),
    integral_add (hi y) (hi b),integral_const_mul,hu,hu]
  norm_num

theorem bridge_events (hs : 0 < s) (ht : 0 < t) (z b : Pose)
    {S : Set Pose} (hS : MeasurableSet S) :
    ContinuousAt (fun y => (conditional A s t z y).real S) b := by
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero (fun _ => dist_nonneg) _ (rho_L1 A hs ht z b)
  intro y
  let R := rho A s t z
  have h (p) : Integrable (R p) base := rho_integrable A hs ht z p
  rw [Real.dist_eq,rho_set A hs ht z y hS,rho_set A hs ht z b hS,
    ← integral_sub (h y).integrableOn (h b).integrableOn]
  have he : Integrable (fun x => |R y x - R b x|) base := ((h y).sub (h b)).abs
  refine le_trans ?_ (setIntegral_le_integral (s := S) he
    (Eventually.of_forall fun x => abs_nonneg _))
  simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
    (μ := base.restrict S) (fun x => R y x - R b x)

end SpatialIto
end Sew
end Lift
end Vision
end BridgeSpectrum
