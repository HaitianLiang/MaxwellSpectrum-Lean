import LocalEntropy

/-! Passing a bounded pointwise limit through the moving outer heat law. -/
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
variable [IsProbabilityMeasure μ]

theorem move_limit (hB : BridgeLaw B) {u M : ℝ} (hu : 0 < u) (z : Pose)
    {f : ℝ → Pose → ℝ} {g : Pose → ℝ} (hm : ∀ h, 0 < h → Measurable (f h))
    (hb : ∀ h, 0 < h → ∀ y, ‖f h y‖ ≤ M) (hg : Measurable g)
    (hp : ∀ y, Tendsto (fun h => f h y) (𝓝[>] 0) (𝓝 (g y))) :
    Tendsto (fun h => run B (u-h) (f h) z) (𝓝[>] 0) (𝓝 (run B u g z)) := by
  let m := fun r => if r = u then g else f (u-r)
  have e : m u = g := if_pos rfl
  have h₁ (r : ℝ) (hr : r ∈ Ioc 0 u) : Measurable (m r) := by
    rcases hr.2.eq_or_lt with hh|hh
    · rw [hh,e]; exact hg
    · simp only [m,if_neg hh.ne]; exact hm _ (sub_pos.mpr hh)
  have h₂ (r : ℝ) (hr : r ∈ Ioc 0 u) (y : Pose) : ‖m r y‖ ≤ M := by
    rcases hr.2.eq_or_lt with hh|hh
    · rw [hh,e]
      exact le_of_tendsto (hp y).norm (by filter_upwards [self_mem_nhdsWithin] with h ht using hb _ ht y)
    · simp only [m,if_neg hh.ne]
      exact hb _ (sub_pos.mpr hh) _
  have h₃ (r : ℝ) (hr : r ∈ Ioc 0 u) : Integrable (m r) (flow B z r) := by
    haveI := flow_probability B hr.1.le z
    exact bounded_int (h₁ r hr) (h₂ r hr)
  have h₄ (y : Pose) : ContinuousWithinAt (fun r => m r y) (Ioc 0 u) u := by
    rw [← continuousWithinAt_diff_self,ContinuousWithinAt,e]
    have ht : Tendsto (fun r => u-r) (𝓝[Ioc 0 u \ {u}] u) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      · simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (a := u) (s := Ioc 0 u \ {u}))).const_sub u
      · filter_upwards [self_mem_nhdsWithin] with r hr
        exact sub_pos.mpr (lt_of_le_of_ne hr.1.2 hr.2)
    refine ((hp y).comp ht).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact congrFun (if_neg (show r ≠ u from hr.2)).symm y
  have ht : Tendsto (fun h => u-h) (𝓝[>] 0) (𝓝[Ioc 0 u] u) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))).const_sub u
    · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hu)] with h hh he
      exact ⟨sub_pos.mpr he,sub_le_self _ (le_of_lt hh)⟩
  have hj := expect_positive B z hB hu (right_mem_Ioc.mpr hu) (fun r hr => hr.1.le) h₃ h₂ h₄
  have he : expectation B z m u = run B u g z := by rw [expectation,e]; rfl
  rw [← he]
  refine (hj.tendsto.comp ht).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hn : u-h ≠ u := (sub_lt_self u hh).ne
  simp only [Function.comp_apply,expectation,m,if_neg hn,sub_sub_cancel,run]

end Regularity
end Sew
end Lift
end Vision
end BridgeSpectrum
