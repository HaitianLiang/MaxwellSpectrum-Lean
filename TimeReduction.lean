import EnergyContinuity

/-! Isolate the three open differential identities without any auxiliary continuity or integrability hypotheses. -/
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

structure TimeIdentities (t d : ℝ) (z : Pose) : Prop where
  first : ∀ u ∈ Ioo 0 (t/4), HasDerivAt (entropy B t d z) (average B t d z gamma u) u
  second : ∀ u ∈ Ioo 0 (t/4), HasDerivAt (average B t d z gamma) (2*average B t d z iter u) u
  third : ∀ u ∈ Ioo 0 (t/4), HasDerivAt (average B t d z extra) (2*average B t d z iterExtra u) u

variable [IsProbabilityMeasure μ]
theorem flow_of_identities (hB : BridgeLaw B) {t d : ℝ} {z : Pose}
    (ht : 0 < t) (h : TimeIdentities B t d z) : FlowLaw B t d z where
  cF := entropy_cont B d hB ht z
  cP := energy_cont B d hB ht z (Or.inl rfl)
  cQ := energy_cont B d hB ht z (Or.inr rfl)
  int := flow_int_all B hB t d z
  first := h.first
  second := h.second
  third := h.third

theorem score_of_identities (hB : BridgeLaw B)
    (j : ∀ t, 0 < t → t ≤ 1 → ∀ d z, TimeIdentities B t d z) :
    ScoreBound B Hscore :=
  score_from_flow B hB fun t ht hu d z =>
    flow_of_identities B hB ht (j t ht hu d z)

theorem wiener_interpolation (A : Wiener μ) {t : ℝ} (ht : 0 < t) (d : ℝ) (z : Pose) :
    let P := pinned A
    ContinuousOn (entropy P t d z) (Icc 0 (t/4)) ∧
    ContinuousOn (average P t d z gamma) (Icc 0 (t/4)) ∧
    ContinuousOn (average P t d z extra) (Icc 0 (t/4)) ∧
    ∀ u ∈ Icc 0 (t/4), ∀ g ∈ observables, Integrable (integrand P t d u g) (flow P z u) :=
  ⟨entropy_cont _ d (pinned_law A) ht z,energy_cont _ d (pinned_law A) ht z (Or.inl rfl),
    energy_cont _ d (pinned_law A) ht z (Or.inr rfl),fun _ hu _ hg =>
      flow_int _ (pinned_law A) t d z hu.1 (left_time ht hu) hg⟩

end Regularity
end Sew
end Lift
end Vision
end BridgeSpectrum
