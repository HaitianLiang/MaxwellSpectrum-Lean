import FlowTail
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Continuity of varying bounded tests under the positive-time laws via conservation of total mass. -/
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

theorem lower_integral {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {F : ι → X → ℝ} {f : X → ℝ}
    (h : ∀ᶠ i in l, Integrable (F i) ν ∧ ∀ x, 0 ≤ F i x)
    (hi : Integrable f ν) (hn : ∀ x, 0 ≤ f x) (he : ∀ x, Tendsto (fun i => F i x) l (𝓝 (f x)))
    {c : ℝ} (hc : c < ∫ x, f x ∂ν) :
    ∀ᶠ i in l, c < ∫ x, F i x ∂ν := by
  have ht : Tendsto (fun i => ∫ x, min (F i x) (f x) ∂ν) l (𝓝 (∫ x, f x ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence f ?_ ?_ hi ?_
    · filter_upwards [h] with i hi'
      exact (hi'.1.inf hi).aestronglyMeasurable
    · filter_upwards [h] with i hi'
      filter_upwards with x
      rw [Real.norm_of_nonneg (le_min (hi'.2 x) (hn x))]; exact min_le_right _ _
    · filter_upwards with x
      simpa only [min_self] using (he x).min (tendsto_const_nhds (x := f x))
  filter_upwards [ht.eventually (lt_mem_nhds hc),h] with i hi' ha
  exact lt_of_lt_of_le hi' (integral_mono (ha.1.inf hi) ha.1 (fun _ => min_le_left _ _))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (B : PinnedGaussian μ)
    [IsProbabilityMeasure μ] {u : ℝ} (z : Pose)

def expectation (f : ℝ → Pose → ℝ) (r : ℝ) := ∫ y, f r y ∂flow B z r

theorem expect_lower (hB : BridgeLaw B) (hu : 0 < u)
    {f : ℝ → Pose → ℝ} {S : Set ℝ} (hs : u ∈ S)
    (hf : ∀ r ∈ S, Integrable (f r) (flow B z r)) (hn : ∀ r ∈ S, ∀ y, 0 ≤ f r y)
    (he : ∀ y, ContinuousWithinAt (fun r => f r y) S u)
    {c : ℝ} (hc : c < expectation B z f u) :
    ∀ᶠ r in 𝓝[S] u, c < expectation B z f r := by
  let P := fun r y => (transition B (2*r) z y).toReal
  let F := fun r y => P r y * f r y
  have H (r : ℝ) (hr : 0 < r) (hr' : r ∈ S) :
      Integrable (F r) base ∧ (∀ y, 0 ≤ F r y) ∧ expectation B z f r = ∫ y, F r y ∂base := by
    have hm := transition_meas B (2*r) z
    have hh : ∀ᵐ y ∂base, transition B (2*r) z y < ⊤ :=
      Eventually.of_forall fun y => (transition_finite B (twice_of_bridge B hB) (by positivity) z y).lt_top
    have hi := hf r hr'
    rw [flow,if_neg hr.ne'] at hi
    exact ⟨(integrable_withDensity_iff_integrable_smul' hm hh).mp hi,
      fun y => mul_nonneg ENNReal.toReal_nonneg (hn r hr' y),by
        rw [expectation,flow,if_neg hr.ne',integral_withDensity_eq_integral_toReal_smul hm hh]; rfl⟩
  have hp : ∀ᶠ r in 𝓝[S] u, 0 < r ∧ r ∈ S :=
    Eventually.and (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hu)) self_mem_nhdsWithin
  have hj (y : Pose) : Tendsto (fun r => F r y) (𝓝[S] u) (𝓝 (F u y)) := by
    have hh : ContinuousWithinAt (fun r => P r y) S u :=
      ((profile_time B hB (show 0 < 2*u by positivity) z.2.2 (y.1-z.1,y.2.1-z.2.1,y.2.2)).comp
        (show ContinuousAt (fun r : ℝ => 2*r) u by fun_prop)).continuousWithinAt
    exact hh.mul (he y)
  rw [(H u hu hs).2.2] at hc
  have ht := lower_integral (F := F) (hp.mono (fun r h =>
    ⟨(H r h.1 h.2).1,(H r h.1 h.2).2.1⟩)) (H u hu hs).1 (H u hu hs).2.1 hj hc
  filter_upwards [ht,hp] with r hr hh
  rw [(H r hh.1 hh.2).2.2]
  exact hr

theorem expect_positive (hB : BridgeLaw B) (hu : 0 < u)
    {f : ℝ → Pose → ℝ} {S : Set ℝ} (hs : u ∈ S) (hS : ∀ r ∈ S, 0 ≤ r)
    (hf : ∀ r ∈ S, Integrable (f r) (flow B z r)) {M : ℝ}
    (hn : ∀ r ∈ S, ∀ y, ‖f r y‖ ≤ M) (he : ∀ y, ContinuousWithinAt (fun r => f r y) S u) :
    ContinuousWithinAt (expectation B z f) S u := by
  have H (c : ℝ) (hc : |c| = 1) :
      ∀ d < M + c * expectation B z f u,
        ∀ᶠ r in 𝓝[S] u, d < M + c * expectation B z f r := by
    let g := fun r y => M+c*f r y
    have hi (r) (hr : r ∈ S) : Integrable (g r) (flow B z r) ∧
        expectation B z g r = M + c * expectation B z f r := by
      haveI := flow_probability B (hS r hr) z
      have h := (hf r hr).const_mul c
      refine ⟨(integrable_const M).add h,?_⟩
      unfold expectation g
      rw [integral_add (integrable_const M) h,integral_const_mul,integral_const]
      simp
    have hn' (r) (hr : r ∈ S) (y : Pose) : 0 ≤ g r y := by
      have h : |c*f r y| ≤ M := by rw [abs_mul,hc,one_mul]; exact hn r hr y
      unfold g; linarith [(abs_le.mp h).1]
    intro d hd
    rw [← (hi u hs).2] at hd
    have hh := expect_lower B z hB hu hs (fun r hr => (hi r hr).1) hn'
      (fun y => continuousWithinAt_const.add (continuousWithinAt_const.mul (he y))) hd
    filter_upwards [hh,self_mem_nhdsWithin] with r hr hr'
    rwa [← (hi r hr').2]
  apply tendsto_order.mpr
  constructor
  · intro d hd
    have hh := H 1 (by simp) (M+d) (by linarith)
    filter_upwards [hh] with r hr
    linarith
  · intro d hd
    have hh := H (-1) (by simp) (M-d) (by linarith)
    filter_upwards [hh] with r hr
    linarith

end Regularity
end Sew
end Lift
end Vision
end BridgeSpectrum
