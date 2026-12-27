import ItoCenter

/-! Pointwise infinitesimal generator at the variance-time convention of the transition density. -/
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
  (A : Wiener μ) {f : Pose → ℝ} {L t : ℝ}

omit [IsProbabilityMeasure μ] in
theorem remainder_bound (hf : ∀ z, Jet f z L) (ht : 0 < t) (z : Pose) :
    ∀ᵐ w ∂sampleLaw μ, ‖remainder f z (speed A t z.2.2 w) t‖ ≤ L * envelope A w ^ 2 := by
  filter_upwards [speed_le A ht z.2.2] with w hw
  let v := speed A t z.2.2 w
  obtain ⟨r,_,hr⟩ := along (hf z).smooth z v ht
  rw [hr,norm_div,Real.norm_of_nonneg two_pos.le]
  have hn := (hf z).nonneg
  have h : ‖Hess f (z+r • v) v v‖ ≤ L * envelope A w ^ 2 := by
    refine ((Hess f (z+r • v)).le_opNorm₂ v v).trans ?_
    rw [sq,← mul_assoc]
    have hx : ‖Hess f (z+r • v)‖ ≤ L := (hf _).snd
    have he : 0 ≤ envelope A w := le_trans zero_le_one (env_one A w)
    gcongr
  exact (div_le_self (norm_nonneg _) (by norm_num : (1:ℝ) ≤ 2)).trans h

theorem draw_generator (hf : ∀ z, Jet f z L) (z : Pose) :
    Tendsto (fun t => ((∫ w, f (draw A t z w) ∂sampleLaw μ) - f z) / t)
      (𝓝[>] 0) (𝓝 (generator f z)) := by
  let R := fun t w => remainder f z (speed A t z.2.2 w) t
  let v := speed A 0 z.2.2
  have hm (t : ℝ) : Measurable (R t) := by
    have hc := (hf z).smooth.continuous.measurable.comp (draw_meas A t z)
    have hd := (fderiv ℝ f z).continuous.measurable.comp (speed_meas A t z.2.2)
    exact ((hc.sub measurable_const).sub (measurable_const.mul hd)).div_const t
  rw [← tangent_trace A f z]
  have he := tendsto_integral_filter_of_dominated_convergence (μ := sampleLaw μ)
    (l := 𝓝[>] (0:ℝ)) (F := R) (f := fun w => Hess f z (v w) (v w) / 2)
    (fun w => L * envelope A w ^ 2)
    (Eventually.of_forall fun t => (hm t).aestronglyMeasurable)
    (by filter_upwards [self_mem_nhdsWithin] with t ht; exact remainder_bound A hf ht z)
    ((envelope_moment A 2).const_mul L) (Eventually.of_forall fun w =>
      second_limit (hf z).smooth z (v := fun t => speed A t z.2.2 w)
        ((speed_cont A z.2.2 w).tendsto.mono_left nhdsWithin_le_nhds))
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hi : Integrable (fun w => f (draw A t z w)) (sampleLaw μ) :=
    bounded_int ((hf z).smooth.continuous.measurable.comp (draw_meas A t z)) (fun w => (hf _).val)
  obtain ⟨hj,hj'⟩ := centered A (t := t) ht z (fderiv ℝ f z)
  change (∫ w, (f (draw A t z w) - f z - √t * fderiv ℝ f z (speed A t z.2.2 w))/t
    ∂sampleLaw μ) = _
  have hs : Integrable (fun w => f (draw A t z w) - f z) (sampleLaw μ) := hi.sub (integrable_const _)
  rw [integral_div,integral_sub hs (hj.const_mul _),
    integral_const_mul,hj',integral_sub hi (integrable_const _)]
  simp

theorem endpoint_expectation (hf : ∀ z, Jet f z L) (hp : ∀ z, f (translate z) = f z)
    (ht : 0 < t) (z : Pose) :
    (∫ w, f (endpoint A t z w) ∂μ.prod μ) = ∫ w, f (draw A t z w) ∂sampleLaw μ := by
  have hm := (hf z).smooth.continuous.measurable
  have hi : Integrable (fun w => f (endpoint A t z w)) (μ.prod μ) :=
    bounded_int (hm.comp (endpoint_meas A t z)) (fun w => (hf _).val)
  have hj : Integrable (fun w => f (draw A t z w)) (sampleLaw μ) :=
    bounded_int (hm.comp (draw_meas A t z)) (fun w => (hf _).val)
  have h (g : Pose → ℝ≥0∞) (hg : Measurable g) (he : ∀ y, g (translate y) = g y) :
      (∫⁻ w, g (endpoint A t z w) ∂μ.prod μ) = ∫⁻ w, g (draw A t z w) ∂sampleLaw μ :=
    (transition_ito A ht z hg he).symm.trans (sample_lintegral A ht z hg he)
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hj,
    h _ hm.ennreal_ofReal (by simp [hp]),h _ hm.neg.ennreal_ofReal (by simp [hp])]

theorem ito_generator (hf : ∀ z, Jet f z L) (hp : ∀ z, f (translate z) = f z) (z : Pose) :
    Tendsto (fun t => ((∫ w, f (endpoint A t z w) ∂μ.prod μ) - f z) / t)
      (𝓝[>] 0) (𝓝 (generator f z)) := by
  refine (draw_generator A hf z).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [endpoint_expectation A hf hp ht]

end SpatialIto
end Sew
end Lift
end Vision
end BridgeSpectrum
