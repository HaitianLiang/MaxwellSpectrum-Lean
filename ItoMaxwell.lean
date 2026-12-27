import ItoPin

/-! The sharp Maxwell limit for the unique midpoint law defined by shrinking-ball conditioning. -/
noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal
namespace BridgeSpectrum
namespace Vision
namespace Lift
namespace Sew
namespace SpatialIto

open Pair.Rotating WienerTree Metric

def IsPinned (T d : ℝ) (ν : Measure Pose) : Prop :=
  IsProbabilityMeasure ν ∧ ∀ S : Set Pose, MeasurableSet S →
    Tendsto (fun r => (joint standard (T/2) (T/2) origin).real (S ×ˢ ball (target d) r) /
      (marginal standard T origin).real (ball (target d) r))
      (𝓝[>] 0) (𝓝 (ν.real S))

theorem unique_pinning {T d : ℝ} (hT : 0 < T) (hd : d ∈ Ioo 0 π) :
    ∃! ν, IsPinned T d ν := by
  haveI : IsProbabilityMeasure (midpoint T d) :=
    conditional_probability standard (half_pos hT) (half_pos hT) _ _
  refine ⟨midpoint T d,⟨inferInstance,fun _ hS => midpoint_by_events hT hd hS⟩,?_⟩
  rintro ν ⟨hp,h⟩
  letI : IsProbabilityMeasure ν := hp
  ext S hS
  have he := tendsto_nhds_unique (h S hS) (midpoint_by_events hT hd hS)
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top ν S)
    (measure_ne_top (midpoint T d) S)).mp he

theorem isPinned_midpoint {T d : ℝ} (hT : 0 < T) (hd : d ∈ Ioo 0 π) :
    IsPinned T d (midpoint T d) :=
  ⟨conditional_probability standard (half_pos hT) (half_pos hT) _ _,
    fun _ hS => midpoint_by_events hT hd hS⟩

theorem pinning_eq {T d : ℝ} (hT : 0 < T) (hd : d ∈ Ioo 0 π) {ν : Measure Pose}
    (hν : IsPinned T d ν) : ν = midpoint T d :=
  (unique_pinning hT hd).unique hν (isPinned_midpoint hT hd)

theorem maxwell_limit :
    (∀ T : ℝ, 0 < T → IsPinned T (π/2) (midpoint T (π/2)) ∧
      ∀ ν, IsPinned T (π/2) ν → ν = midpoint T (π/2)) ∧
    Tendsto (fun t : ℝ => t ^ ((3:ℝ)/2) * exp (π^2/(8*t)) *
      smoothGap (midpoint t (π/2))) (𝓝[>] 0)
      (𝓝 (16*√(2*(π^2-4)/(π*(3*π^2-4))))) ∧
    ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < smoothGap (midpoint t (π/2)) ∧
      IsGreatest (smoothRates (midpoint t (π/2))) (smoothGap (midpoint t (π/2))) := by
  have hd : π/2 ∈ Ioo (0:ℝ) π := ⟨half_pos pi_pos,by linarith [pi_pos]⟩
  refine ⟨fun _ ht => ⟨isPinned_midpoint ht hd,fun _ hν => pinning_eq ht hd hν⟩,
    canonical_maxwell.1.congr' ?_,?_⟩
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rw [midpoint_law ht]
  · filter_upwards [self_mem_nhdsWithin,canonical_maxwell.2] with t ht h
    rw [midpoint_law ht]
    exact h.2

theorem compact_window {S : Set ℝ} (hs : IsCompact S) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ a ∈ S, let d := π/2-t*a
      IsPinned t d (midpoint t d) ∧
      |t ^ ((3:ℝ)/2) * exp (π^2/(8*t)) * smoothGap (midpoint t d) -
        16*√(2*(π^2-4)/(π*(3*π^2-4))) * Real.cosh (π*a/2)| < ε ∧
      0 < smoothGap (midpoint t d) ∧
      IsGreatest (smoothRates (midpoint t d)) (smoothGap (midpoint t d)) := by
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn (continuous_id (X := ℝ)).continuousOn
  have h : Tendsto (fun t : ℝ => t*C) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using h0.mul_const C
  filter_upwards [self_mem_nhdsWithin,canonical_window hs he,
    h.eventually (gt_mem_nhds (half_pos pi_pos))] with t ht hw hsmall
  intro a ha
  have ht' : 0 < t := ht
  have hb : |a| ≤ C := hC a ha
  have hd : π/2-t*a ∈ Ioo (0:ℝ) π := by
    have hl : t*C < π/2 := hsmall
    constructor <;> linarith [mul_le_mul_of_nonneg_left (abs_le.mp hb).2 ht'.le,
      mul_le_mul_of_nonneg_left (abs_le.mp hb).1 ht'.le]
  refine ⟨isPinned_midpoint ht' hd,?_⟩
  dsimp only
  rw [midpoint_law ht']
  exact ⟨(hw a ha).1,(hw a ha).2.2⟩

end SpatialIto
end Sew
end Lift
end Vision
end BridgeSpectrum
