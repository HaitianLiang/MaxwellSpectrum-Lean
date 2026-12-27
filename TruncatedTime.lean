import UniformProfile

/-! Continuity under varying polynomial majorants by an integrable truncation. -/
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

theorem truncate_cont {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {f : ℝ → X → ℝ} {S : Set ℝ} {u : ℝ} (hu : u ∈ S)
    (hf : ∀ t ∈ S, Integrable (f t) ν) (hn : ∀ t ∈ S, ∀ x, 0 ≤ f t x)
    (hc : ∀ᵐ x ∂ν, ContinuousAt (fun t => f t x) u)
    {M : ℝ} (hM : 0 ≤ M)
    (he : ∀ δ : ℝ, 0 < δ → ∃ w : X → ℝ, Integrable w ν ∧ (∀ x, 0 ≤ w x) ∧
      ∀ t ∈ S, ∃ g : X → ℝ, Integrable g ν ∧ (∫ x, g x ∂ν) ≤ δ*M ∧
        ∀ᵐ x ∂ν, 0 ≤ g x ∧ f t x ≤ w x + g x) :
    ContinuousWithinAt (fun t => ∫ x, f t x ∂ν) S u := by
  rw [ContinuousWithinAt,Metric.tendsto_nhds]
  intro ε hε
  let δ := ε/(4*(M+1))
  have hd : 0 < δ := by unfold δ; positivity
  have hl : δ*M < ε/4 := by
    have h : δ*(4*(M+1))=ε := div_mul_cancel₀ _ (by positivity)
    linarith
  obtain ⟨w,hw,hw',hg⟩ := he δ hd
  let F := fun t x => min (f t x) (w x)
  have hi (t) (ht : t ∈ S) : Integrable (F t) ν := (hf t ht).inf hw
  have hb (t) (ht : t ∈ S) (x) : ‖F t x‖ ≤ w x := by
    rw [Real.norm_of_nonneg (le_min (hn t ht x) (hw' x))]
    exact min_le_right _ _
  have h : Tendsto (fun t => ∫ x, F t x ∂ν) (𝓝[S] u) (𝓝 (∫ x, F u x ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence w ?_
      (Eventually.mono self_mem_nhdsWithin fun t ht => Eventually.of_forall (hb t ht)) hw ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hi t ht).aestronglyMeasurable
    · filter_upwards [hc] with x hx
      exact (hx.tendsto.min (tendsto_const_nhds (x := w x))).mono_left nhdsWithin_le_nhds
  have err (t) (ht : t ∈ S) : |(∫ x, f t x ∂ν) - ∫ x, F t x ∂ν| ≤ δ*M := by
    obtain ⟨g,hg,hg',he'⟩ := hg t ht
    rw [abs_of_nonneg (sub_nonneg.mpr (integral_mono (hi t ht) (hf t ht) fun _ => min_le_left _ _)),
      ← integral_sub (hf t ht) (hi t ht)]
    refine (integral_mono_ae ((hf t ht).sub (hi t ht)) hg ?_).trans hg'
    filter_upwards [he'] with x hx
    change f t x - min (f t x) (w x) ≤ g x
    rw [sub_le_iff_le_add,← sub_le_iff_le_add']
    exact le_min (sub_le_self _ hx.1) (by linarith [hx.2])
  filter_upwards [self_mem_nhdsWithin,Metric.tendsto_nhds.mp h (ε/2) (by positivity)] with t ht h'
  rw [Real.dist_eq,abs_lt] at h' ⊢
  have h₁ := abs_le.mp (err t ht)
  have h₂ := abs_le.mp (err u hu)
  constructor <;> linarith

end Regularity
end Sew
end Lift
end Vision
end BridgeSpectrum
