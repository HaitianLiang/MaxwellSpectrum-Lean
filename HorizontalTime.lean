import TwistLimit

/-! Horizontal Fisher differentiation with both noncommuting frame corrections. -/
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

open Radial
variable {k : Pose → ℝ} {L : ℝ}

theorem gamma_cost (hk : Control k L) (z : Pose) :
    tangentCost k z (direction 0 z)+tangentCost k z (direction 1 z)+correction k z =
      obs iter k z := by
  unfold correction tangentCost
  rw [hk.cross_grad,hk.cross_grad,
    hk.hess_symm z (direction 1 z) (direction 0 z),hk.hess_symm z (direction 1 z) (Y z)]
  simp only [show (direction 0 z).2.2=0 from rfl,show (direction 1 z).2.2=1 from rfl,
    S,mul_pow,sq_sqrt (hk.pos z).le]
  unfold hessAt scoreAt obs iter logData
  dsimp; ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (A : Wiener μ)
    [IsProbabilityMeasure μ] {h : ℝ}

theorem gamma_step (hk : Control k L) (hh : 0 < h) (z : Pose) :
    run (pinned A) h (obs gamma k) z =
      ((∫ w, carried A k h z (direction 0 z) w^2 ∂sampleLaw μ) +
      (∫ w, carried A k h z (direction 1 z) w^2 ∂sampleLaw μ)) +
      sigma h^2 * ∫ w, adjust A k h z w ∂sampleLaw μ := by
  have hm : gamma ∈ observables := by simp [observables]
  rw [sample_run A hh z (f := obs gamma k) (obs_cont hk.smooth hk.pos hm).measurable
    (hk.obs_limit hm) (hk.obs_per (Or.inl rfl))]
  have ha := (carry_split A hk hh z _ (unit_frame z).1).1
  have hb := (carry_split A hk hh z _ (unit_frame z).2.1).1
  have hc : Integrable (fun w => carried A k h z (direction 0 z) w^2 +
      carried A k h z (direction 1 z) w^2) (sampleLaw μ) := ha.add hb
  obtain ⟨hd,he⟩ := lead_zero A hh z k
  have hj : Integrable (fun w => (carried A k h z (direction 0 z) w^2 +
      carried A k h z (direction 1 z) w^2)+2*sigma h*lead A k h z w) (sampleLaw μ) :=
    hc.add (hd.const_mul _)
  have hi := (adjust_int A L).mono' (adjust_meas A hk h z).aestronglyMeasurable
    (adjust_bound A hk hh z)
  simp_rw [adjust_identity A hk hh z]
  rw [integral_add hj (hi.const_mul _),integral_add hc (hd.const_mul _),
    integral_add ha hb,integral_const_mul,integral_const_mul,he,mul_zero,add_zero]

theorem gamma_gap (hk : Control k L) (hs : Stable A k) (hh : 0 < h) (z : Pose) :
    diffObs A gamma k h z =
      carryGap A k h z (direction 0 z)+carryGap A k h z (direction 1 z) +
      2*(∫ w, adjust A k h z w ∂sampleLaw μ) := by
  obtain ⟨_,hc⟩ := hs h hh
  rw [diffObs,gamma_step A hk hh,gamma_eq hc z,carryGap,carryGap,sigma_sq hh]
  field_simp; ring

theorem gamma_local (hk : Control k L) (hs : Stable A k) :
    (∃ M, ∀ h, 0 < h → ∀ y, ‖diffObs A gamma k h y‖ ≤ M) ∧
      ∀ y, Tendsto (fun h => diffObs A gamma k h y) (𝓝[>] 0) (𝓝 (2*obs iter k y)) := by
  constructor
  · refine ⟨varCap A L+varCap A L+2*(∫ w, adjustCap A L w ∂sampleLaw μ),fun h hh y => ?_⟩
    obtain ⟨_,hc⟩ := hs h hh
    rw [gamma_gap A hk hs hh]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      (carried_bound A hk hh hc y _ (unit_frame y).1)
      (carried_bound A hk hh hc y _ (unit_frame y).2.1))) ?_)
    rw [norm_mul,Real.norm_of_nonneg two_pos.le]
    exact mul_le_mul_of_nonneg_left
      (norm_integral_le_of_norm_le (adjust_int A L) (adjust_bound A hk hh y)) two_pos.le
  intro y
  rw [← gamma_cost hk,mul_add,mul_add]
  refine (((carried_limit A hk hs y _ (unit_frame y).1).add
    (carried_limit A hk hs y _ (unit_frame y).2.1)).add
      ((adjust_expectation A hk y).const_mul 2)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact (gamma_gap A hk hs hh y).symm

theorem gamma_time {t : ℝ} (ht : 0 < t) (d : ℝ) (z : Pose)
    (u : ℝ) (hu : u ∈ Ioo 0 (t/4)) :
    HasDerivAt (average (pinned A) t d z gamma)
      (2*average (pinned A) t d z iter u) u :=
  fisher_time A ht d z (Or.inl rfl) (Or.inl rfl) (fun _ _ => gamma_local A) u hu

theorem wiener_identities {t : ℝ} (ht : 0 < t) (d : ℝ) (z : Pose) :
    TimeIdentities (pinned A) t d z :=
  ⟨entropy_time A ht d z,gamma_time A ht d z,extra_time A ht d z⟩

theorem wiener_flow {t : ℝ} (ht : 0 < t) (d : ℝ) (z : Pose) : FlowLaw (pinned A) t d z :=
  flow_of_identities _ (pinned_law A) ht (wiener_identities A ht d z)

theorem wiener_score : ScoreBound (pinned A) Hscore :=
  score_of_identities _ (pinned_law A) fun _ ht _ => wiener_identities A ht

end Regularity
end Sew
end Lift
end Vision
end BridgeSpectrum
