import ItoBridge

/-! Disintegration of actual independent Wiener steps against all nonnegative measurable joint tests. -/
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
  (A : Wiener μ) {s t : ℝ} {F : Pose × Pose → ℝ≥0∞}

def twoSteps (s t : ℝ) (z : Pose) (p : (Ω × Ω) × (Ω × Ω)) : Pose × Pose :=
  (evolve A s z p.1, evolve A t (evolve A s z p.1) p.2)

theorem twoSteps_meas (s t : ℝ) (z : Pose) : Measurable (twoSteps A s t z) := by
  have h : Measurable (fun p : (Ω × Ω) × (Ω × Ω) => evolve A s z p.1) :=
    (evolve_meas A s z).comp measurable_fst
  simpa only [Function.uncurry,Function.comp_def,twoSteps] using
    h.prodMk ((evolve_joint A t).comp (h.prodMk measurable_snd))

theorem twoSteps_forward (hs : 0 < s) (ht : 0 < t) (z : Pose) (hF : Measurable F) :
    (∫⁻ p, F (twoSteps A s t z p) ∂(μ.prod μ).prod (μ.prod μ)) =
    ∫⁻ x, transition (pinned A) s z x *
      (∫⁻ y, transition (pinned A) t x y * F (x,y) ∂base) ∂base := by
  haveI : SFinite base := by unfold base; infer_instance
  let g := fun x => ∫⁻ y, transition (pinned A) t x y * F (x,y) ∂base
  have hg : Measurable g :=
    ((transition_joint _ (pinned_law A) ht).mul hF).lintegral_prod_right'
  rw [lintegral_prod (fun p => F (twoSteps A s t z p))
    (hF.comp (twoSteps_meas A s t z)).aemeasurable,← evolve_test A hs z hg]
  apply lintegral_congr
  intro w
  exact evolve_test A ht (evolve A s z w) (f := fun y => F (evolve A s z w,y))
    (hF.comp (measurable_const.prodMk measurable_id))

theorem disintegrate (hs : 0 < s) (ht : 0 < t) (z : Pose) (hF : Measurable F) :
    (∫⁻ p, F (twoSteps A s t z p) ∂(μ.prod μ).prod (μ.prod μ)) =
    ∫⁻ y, ∫⁻ x, F (x,y) ∂conditional A s t z y ∂marginal A (s+t) z := by
  haveI : SFinite base := by unfold base; infer_instance
  have hm (y : Pose) : Measurable (fun x => F (x,y)) := hF.comp (measurable_id.prodMk measurable_const)
  have hn (x : Pose) : Measurable (fun y => transition (pinned A) t x y * F (x,y)) :=
    (transition_meas _ _ _).mul (hF.comp (measurable_const.prodMk measurable_id))
  rw [twoSteps_forward A hs ht z hF,marginal_eq A (add_pos hs ht) z,
    lintegral_withDensity_eq_lintegral_mul _ (transition_meas _ _ _) (weighted_meas A s ht z hF)]
  simp only [Pi.mul_apply,cancellation A hs ht z _ (hm _),← lintegral_const_mul _ (hn _)]
  have hh : Measurable (fun p : Pose × Pose =>
      transition (pinned A) s z p.1 * (transition (pinned A) t p.1 p.2 * F (p.1,p.2))) :=
    ((transition_meas (pinned A) s z).comp measurable_fst).mul
      ((transition_joint _ (pinned_law A) ht).mul hF)
  rw [lintegral_lintegral_swap (f := fun x y =>
    transition (pinned A) s z x * (transition (pinned A) t x y * F (x,y))) hh.aemeasurable]
  simp only [via,mul_assoc]

theorem terminal (hs : 0 < s) (ht : 0 < t) (z : Pose) :
    ((μ.prod μ).prod (μ.prod μ)).map (fun p => (twoSteps A s t z p).2) =
      marginal A (s+t) z := by
  ext S hS
  have hm : Measurable (S.indicator (fun _ => (1:ℝ≥0∞))) := measurable_const.indicator hS
  have h := disintegrate A hs ht z (F := fun p => S.indicator (fun _ => 1) p.2)
    (hm.comp measurable_snd)
  have hy (y : Pose) : (∫⁻ _x, S.indicator (fun _ => (1:ℝ≥0∞)) y ∂conditional A s t z y) =
      S.indicator (fun _ => (1:ℝ≥0∞)) y := by
    haveI := conditional_probability A hs ht z y
    simp
  have ht' : Measurable (fun p => (twoSteps A s t z p).2) := (twoSteps_meas A s t z).snd
  simp only [hy,← lintegral_map hm ht'] at h
  simpa [lintegral_indicator hS] using h

end SpatialIto
end Sew
end Lift
end Vision
end BridgeSpectrum
