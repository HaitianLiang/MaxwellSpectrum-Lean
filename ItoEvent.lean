import ItoVersion

/-! Joint event probabilities and positive mass of endpoint balls inside the angular chart. -/
noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal
namespace BridgeSpectrum
namespace Vision
namespace Lift
namespace Sew
namespace SpatialIto

open Pair.Rotating Regularity Metric
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  (A : Wiener μ) {s t : ℝ}

theorem marginal_probability (t : ℝ) (z : Pose) : IsProbabilityMeasure (marginal A t z) :=
  isProbabilityMeasure_map (evolve_meas A t z).aemeasurable

theorem ball_pos (ht : 0 < t) (z b : Pose) (hb : b.2.2 ∈ Ioo 0 π) {r : ℝ} (hr : 0 < r) :
    0 < (marginal A t z).real (ball b r) := by
  haveI := marginal_probability A t z
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  apply ne_of_gt
  rw [marginal_eq A ht z,withDensity_apply _ measurableSet_ball,
    lintegral_pos_iff_support (transition_meas _ _ _)]
  have he : Function.support (transition (pinned A) t z) = univ :=
    eq_univ_of_forall fun y => (transition_all _ (pinned_law A) ht z y).1.ne'
  rw [he,Measure.restrict_apply_univ,base,Measure.restrict_apply measurableSet_ball]
  let U := {y : Pose | y.2.2 ∈ Ioo 0 π}
  have ho : IsOpen U := isOpen_Ioo.preimage (continuous_snd.comp continuous_snd)
  have hU : U ⊆ fundamental := fun _ h => ⟨h.1.le,h.2⟩
  exact ((isOpen_ball.inter ho).measure_pos volume ⟨b,mem_ball_self hr,hb⟩).trans_le
    (measure_mono (inter_subset_inter_right _ hU))

def joint (s t : ℝ) (z : Pose) : Measure (Pose × Pose) :=
  ((μ.prod μ).prod (μ.prod μ)).map (twoSteps A s t z)

theorem joint_event (hs : 0 < s) (ht : 0 < t) (z : Pose) {S U : Set Pose}
    (hS : MeasurableSet S) (hU : MeasurableSet U) :
    (joint A s t z).real (S ×ˢ U) =
      ∫ y in U, (conditional A s t z y).real S ∂marginal A (s+t) z := by
  let F := (S ×ˢ U).indicator (fun _ => (1:ℝ≥0∞))
  have hm : Measurable F := measurable_const.indicator (hS.prod hU)
  have he := disintegrate A hs ht z hm
  rw [← lintegral_map hm (twoSteps_meas _ _ _ _)] at he
  have h (y : Pose) : (∫⁻ x, F (x,y) ∂conditional A s t z y) =
      U.indicator (fun y => conditional A s t z y S) y := by
    by_cases hy : y ∈ U
    · have hx : (fun x => F (x,y)) = S.indicator (fun _ => 1) := by
        funext x
        by_cases hx : x ∈ S
        · exact (Set.indicator_of_mem (show (x,y) ∈ S ×ˢ U from ⟨hx,hy⟩) _).trans
            (Set.indicator_of_mem hx (fun _ => (1:ℝ≥0∞))).symm
        · simp [F,Set.indicator,hx,show (x,y) ∉ S ×ˢ U from fun h => hx h.1]
      rw [hx,lintegral_indicator hS,Set.indicator_of_mem hy]
      simp
    · simp [F,Set.indicator,hy]
  simp_rw [h] at he
  rw [lintegral_indicator hU] at he
  have hk : joint A s t z (S ×ˢ U) =
      ∫⁻ y in U, conditional A s t z y S ∂marginal A (s+t) z := by
    simpa [F,joint,lintegral_indicator (hS.prod hU)] using he
  have ha : Measurable (fun y => conditional A s t z y S) :=
    (Measure.measurable_coe hS).comp (conditional_meas A s ht z)
  have hf (y) : conditional A s t z y S < ⊤ := by
    haveI := conditional_probability A hs ht z y
    exact measure_lt_top _ _
  simp only [measureReal_def,hk,integral_toReal ha.aemeasurable (Eventually.of_forall hf)]

end SpatialIto
end Sew
end Lift
end Vision
end BridgeSpectrum
