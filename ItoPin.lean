import ItoEvent

/-! Pinning a fixed endpoint by conditioning two independent steps on shrinking balls. -/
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

theorem pinning (hs : 0 < s) (ht : 0 < t) (z b : Pose) (hb : b.2.2 ∈ Ioo 0 π)
    {S : Set Pose} (hS : MeasurableSet S) :
    Tendsto (fun r => (joint A s t z).real (S ×ˢ ball b r) /
      (marginal A (s+t) z).real (ball b r)) (𝓝[>] 0) (𝓝 ((conditional A s t z b).real S)) := by
  let ν := marginal A (s+t) z
  haveI : IsProbabilityMeasure ν := marginal_probability A _ _
  let g := fun y => (conditional A s t z y).real S
  have hm : Measurable g :=
    ((Measure.measurable_coe hS).comp (conditional_meas A s ht z)).ennreal_toReal
  have hi : Integrable g ν := by
    refine bounded_int (M := 1) hm fun y => ?_
    haveI := conditional_probability A hs ht z y
    exact (Real.norm_of_nonneg measureReal_nonneg).trans_le measureReal_le_one
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff_ball.mp
    ((bridge_events A hs ht z b hS).tendsto.eventually (Metric.ball_mem_nhds _ (half_pos hε)))
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds hδ)] with r hr hr'
  have hp : 0 < ν.real (ball b r) := ball_pos A (add_pos hs ht) z b hb hr
  have ha (x) (hx : x ∈ ball b r) : |g x - g b| < ε/2 := by
    rw [← Real.dist_eq]
    exact h x ((mem_ball.mp hx).trans hr')
  have hlo := setIntegral_mono_on (μ := ν) (f := fun _ => g b - ε/2) (g := g)
    (integrable_const _) hi.integrableOn (s := ball b r) measurableSet_ball
    (fun x hx => by linarith [(abs_lt.mp (ha x hx)).1])
  have hhi := setIntegral_mono_on (μ := ν) (f := g) (g := fun _ => g b + ε/2)
    hi.integrableOn (integrable_const _) (s := ball b r) measurableSet_ball
    (fun x hx => by linarith [(abs_lt.mp (ha x hx)).2])
  rw [setIntegral_const,smul_eq_mul,mul_comm] at hlo hhi
  rw [Real.dist_eq,joint_event A hs ht z hS measurableSet_ball]
  change |(∫ x in ball b r, g x ∂ν) / ν.real (ball b r) - g b| < ε
  exact abs_lt.mpr ⟨by linarith [(le_div_iff₀ hp).mpr hlo],
    by linarith [(div_le_iff₀ hp).mpr hhi]⟩

open WienerTree

def midpoint (T d : ℝ) := conditional standard (T/2) (T/2) origin (target d)

theorem midpoint_by_events {T d : ℝ} (hT : 0 < T) (hd : d ∈ Ioo 0 π)
    {S : Set Pose} (hS : MeasurableSet S) :
    Tendsto (fun r => (joint standard (T/2) (T/2) origin).real (S ×ˢ ball (target d) r) /
      (marginal standard T origin).real (ball (target d) r))
      (𝓝[>] 0) (𝓝 ((midpoint T d).real S)) := by
  simpa only [add_halves] using
    pinning standard (half_pos hT) (half_pos hT) origin (target d) hd hS

theorem midpoint_law {T : ℝ} (hT : 0 < T) (d : ℝ) :
    midpoint T d = law (pinned standard) T d := equal_legs standard hT d

end SpatialIto
end Sew
end Lift
end Vision
end BridgeSpectrum
