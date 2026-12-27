import TransportBounds

/-! Differentiation in the initial pose through both orders for the coupled endpoint distribution. -/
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
    [IsProbabilityMeasure μ] {k : Pose → ℝ} {L h : ℝ}

theorem pull_int (hk : Control k L) (hh : 0 < h) (z v : Pose) :
    Integrable (pull A k (2*h) z v) (sampleLaw μ) := by
  have ht := mul_pos two_pos hh
  have hi : Integrable (mass A (2*h)) (sampleLaw μ) := by simpa using mass_int A (2*h) 1
  exact (hi.const_mul (L*‖v‖)).mono' (pull_meas A hk.smooth _ z v v).1.aestronglyMeasurable
    ((pull_bounds A hk ht le_rfl v v).mono fun w hw => (hw z).1)

theorem pull_deriv (hk : Control k L) (hh : 0 < h) (z v : Pose) :
    HasDerivAt (fun r : ℝ => run (pinned A) h k (z+r • v))
      (∫ w, pull A k (2*h) z v w ∂sampleLaw μ) 0 := by
  let F := fun (r : ℝ) w => k (draw A (2*h) (z+r • v) w)
  let D := fun (r : ℝ) => pull A k (2*h) (z+r • v) v
  have hm (r : ℝ) : Measurable (F r) :=
    hk.smooth.continuous.measurable.comp (draw_meas A _ _)
  have ht := mul_pos two_pos hh
  have hi : Integrable (mass A (2*h)) (sampleLaw μ) := by simpa using mass_int A (2*h) 1
  have hd (r : ℝ) (w) : HasDerivAt (fun s => F s w) (D r w) r :=
    (d₁ hk.smooth _).hasFDerivAt.comp_hasDerivAt r (draw_ray A (2*h) z v w r)
  have he := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := sampleLaw μ)
    (F := F) (F' := D) (x₀ := 0) zero_lt_one
    (Eventually.of_forall fun r => (hm r).aestronglyMeasurable)
    (bounded_int (hm 0) (fun w => (hk.jet _).val))
    (pull_meas A hk.smooth (2*h) (z+(0:ℝ) • v) v v).1.aestronglyMeasurable
    ((pull_bounds A hk ht le_rfl v v).mono fun w hw r _ => (hw _).1)
    (hi.const_mul (L*‖v‖)) (Eventually.of_forall fun w s _ => hd s w)
  simp_rw [sample_run A hh _ hk.smooth.continuous.measurable (fun x => (hk.jet x).val) hk.per]
  simpa only [F,D,zero_smul,add_zero] using he.2

theorem pull_eq (hk : Control k L) (hh : 0 < h) (z v : Pose)
    (hc : Differentiable ℝ (run (pinned A) h k)) :
    fderiv ℝ (run (pinned A) h k) z v = ∫ w, pull A k (2*h) z v w ∂sampleLaw μ :=
  (ray_test hc z v).unique (pull_deriv A hk hh z v)

theorem pullTwo_eq (hk : Control k L) (hh : 0 < h) (z u v : Pose)
    (hc : ContDiff ℝ 2 (run (pinned A) h k)) :
    fderiv ℝ (fderiv ℝ (run (pinned A) h k)) z u v =
      ∫ w, pullTwo A k (2*h) z u v w ∂sampleLaw μ := by
  let F := fun (r : ℝ) => pull A k (2*h) (z+r • u) v
  let D := fun (r : ℝ) => pullTwo A k (2*h) (z+r • u) u v
  have ht := mul_pos two_pos hh
  have he := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := sampleLaw μ)
    (F := F) (F' := D) (x₀ := 0) zero_lt_one
    (Eventually.of_forall fun r => (pull_int A hk hh (z+r • u) v).aestronglyMeasurable)
    (pull_int A hk hh (z+(0:ℝ) • u) v)
    (pull_meas A hk.smooth (2*h) (z+(0:ℝ) • u) u v).2.aestronglyMeasurable
    ((pull_bounds A hk ht le_rfl u v).mono fun w hw r _ => (hw _).2)
    ((mass_int A (2*h) 2).const_mul (2*L*‖u‖*‖v‖))
    (Eventually.of_forall fun w s _ => pull_ray A hk.smooth _ z u v w s)
  apply (ray_grad hc z u v).unique
  simp_rw [fun y => pull_eq A hk hh y v (d₁ hc)]
  simpa only [F,D,zero_smul,add_zero] using he.2

end Regularity
end Sew
end Lift
end Vision
end BridgeSpectrum
