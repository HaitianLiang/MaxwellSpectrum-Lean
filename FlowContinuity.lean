import FlowPositive

/-! Continuity of moving periodic expectations including the Dirac endpoint. -/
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
    [IsProbabilityMeasure μ] (z : Pose) {M : ℝ} {S : Set ℝ} {f : ℝ → Pose → ℝ}

theorem expect_error {r ε δ : ℝ} (hr : 0 < r) (hd : 0 < δ) (he : 0 < ε) (hM : 0 ≤ M)
    (hf : Integrable (f r) (flow B z r)) (hb : ∀ y, ‖f r y‖ ≤ M) (hb' : ‖f 0 z‖ ≤ M)
    (hp : ∀ n y, f r (shifted n y) = f r y)
    (h : ∀ y, dist y z < δ → dist (f r y) (f 0 z) < ε) :
    dist (expectation B z f r) (f 0 z) ≤ ε + escapeCost (2*r) δ * (2*M) := by
  let ν := flow B z r
  haveI : IsProbabilityMeasure ν := flow_probability B hr.le z
  have hi := (integrable_const (μ := ν) (2*M)).indicator (remote_meas z δ)
  have hm := norm_integral_le_of_norm_le (f := fun y => f r y - f 0 z)
    ((integrable_const ε).add hi) (by
      filter_upwards with y
      change ‖f r y - f 0 z‖ ≤ ε + (remote z δ).indicator (fun _ => 2*M) y
      by_cases hy : y ∈ remote z δ
      · rw [indicator_of_mem hy]
        exact (norm_sub_le _ _).trans (by linarith [hb y])
      · rw [indicator_of_not_mem hy,add_zero,← dist_eq_norm]
        unfold remote at hy
        simp only [mem_setOf_eq,not_forall,not_le] at hy
        obtain ⟨n,hn⟩ := hy
        simpa only [hp] using (h _ hn).le)
  rw [integral_sub hf (integrable_const _),integral_add' (integrable_const ε) hi,
    integral_indicator_const _ (remote_meas _ _),integral_const,integral_const] at hm
  have hν : (flow B z r).real univ = 1 := by
    change ν.real univ = 1
    rw [measureReal_def,measure_univ,ENNReal.toReal_one]
  simp only [ν,hν,one_smul,smul_eq_mul,one_mul] at hm
  rw [dist_eq_norm]
  exact hm.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (remote_mass B hr hd z) (by positivity)))

theorem expect_zero (hu : (0:ℝ) ∈ S) (hS : ∀ r ∈ S, 0 ≤ r)
    (hf : ∀ r ∈ S, Integrable (f r) (flow B z r)) (hM : 0 ≤ M)
    (hn : ∀ r ∈ S, ∀ y, ‖f r y‖ ≤ M)
    (hp : ∀ r ∈ S, ∀ n y, f r (shifted n y) = f r y)
    (he : ContinuousAt (Function.uncurry f) (0,z)) :
    ContinuousWithinAt (expectation B z f) S 0 := by
  have hh : expectation B z f 0 = f 0 z := by simp [expectation,flow]
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ,hd,h⟩ := Metric.continuousAt_iff.mp he (ε/2) (half_pos hε)
  have hl := (escape_limit δ hd).mul_const (2*M)
  rw [zero_mul] at hl
  obtain ⟨η,hη,h'⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (hl.eventually (gt_mem_nhds (half_pos hε))))
  refine ⟨min δ η,lt_min hd hη,fun r hr hd' => ?_⟩
  rcases (hS r hr).eq_or_lt with e|h₁
  · rw [← e,dist_self]; exact hε
  rw [hh]
  obtain ⟨hr₁,hr₂⟩ := lt_min_iff.mp hd'
  have hv : escapeCost (2*r) δ*(2*M) < ε/2 := h' hr₂ h₁
  refine lt_of_le_of_lt (expect_error B z h₁ hd (half_pos hε) hM (hf r hr) (hn r hr)
    (hn _ hu z) (hp r hr) ?_) (by linarith)
  intro y hy
  exact h (x := (r,y)) (by rw [Prod.dist_eq]; exact max_lt hr₁ hy)

theorem expect_cont (hB : BridgeLaw B) (hS : ∀ r ∈ S, 0 ≤ r) (hM : 0 ≤ M)
    (hn : ∀ r ∈ S, ∀ y, ‖f r y‖ ≤ M)
    (hp : ∀ r ∈ S, ∀ n y, f r (shifted n y) = f r y)
    (he : ∀ r ∈ S, ∀ y, ContinuousAt (Function.uncurry f) (r,y)) :
    ContinuousOn (expectation B z f) S := by
  have hf (r) (hr : r ∈ S) : Integrable (f r) (flow B z r) := by
    haveI := flow_probability B (hS r hr) z
    have hc : Continuous (f r) := continuous_iff_continuousAt.mpr fun y =>
      (he r hr y).comp (continuousAt_const.prodMk_nhds continuousAt_id)
    exact (integrable_const M).mono' hc.aestronglyMeasurable (Eventually.of_forall (hn r hr))
  intro r hr
  rcases (hS r hr).eq_or_lt with e|h
  · subst r
    exact expect_zero B z hr hS hf hM hn hp (he _ hr _)
  · apply expect_positive B z hB h hr hS hf hn
    intro y
    exact (he r hr y).tendsto.comp ((tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds)

end Regularity
end Sew
end Lift
end Vision
end BridgeSpectrum
