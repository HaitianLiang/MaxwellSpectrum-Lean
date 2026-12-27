import CarriedVariance

/-! Exact local limit for each transported directional Fisher energy. -/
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

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (A : Wiener μ)
    [IsProbabilityMeasure μ] {k : Pose → ℝ} {L h L' : ℝ}

theorem carried_mean (hk : Control k L) (hh : 0 < h) (hc : Control (run (pinned A) h k) L')
    (z v : Pose) (hv : ‖v‖ ≤ 1) :
    fderiv ℝ (run (pinned A) h k) z v =
    sigma h * (∫ w, weighted A k h z v w ∂sampleLaw μ) + refScore k h z v*run (pinned A) h k z := by
  have he : pull A k (2*h) z v = fun w =>
      sigma h * weighted A k h z v w + refScore k h z v * sampleRoot A k h z w ^ 2 := by
    funext w
    have h₀ : pull A k (2*h) z v w = sampleRoot A k h z w*carried A k h z v w :=
      (hk.S_pull _ _).symm
    rw [h₀,carry_sum A hh]
    unfold weighted sampleRoot
    ring
  rw [pull_eq A hk hh z v (d₁ hc.smooth),he,
    integral_add ((weighted_int A hk hh z v hv).const_mul _) ((sampleRoot_spec A hk hh z).1.const_mul _),
    integral_const_mul,integral_const_mul,(sampleRoot_spec A hk hh z).2]

theorem carried_identity (hk : Control k L) (hh : 0 < h) (hc : Control (run (pinned A) h k) L')
    (z v : Pose) (hv : ‖v‖ ≤ 1) :
    carryGap A k h z v = 2*((∫ w, residual A k h z v w ^ 2 ∂sampleLaw μ) -
      (∫ w, weighted A k h z v w ∂sampleLaw μ)^2/run (pinned A) h k z) := by
  have hp := hc.pos z
  have he : S (run (pinned A) h k) z v ^ 2 =
      (fderiv ℝ (run (pinned A) h k) z v)^2/run (pinned A) h k z := by
    rw [← hc.S_pull z v,mul_pow,sq_sqrt hp.le,mul_div_cancel_left₀ _ hp.ne']
  rw [carryGap,he]
  exact carry_algebra hh hp (carried_mean A hk hh hc z v hv) (carry_split A hk hh z v hv).2

def varCap (L : ℝ) := 2*((7*coef L^3)^2 * ∫ w, envelope A w^4 ∂sampleLaw μ)

theorem carried_bound (hk : Control k L) (hh : 0 < h) (hc : Control (run (pinned A) h k) L')
    (z v : Pose) (hv : ‖v‖ ≤ 1) : ‖carryGap A k h z v‖ ≤ varCap A L := by
  obtain ⟨hi,he⟩ := sampleRoot_spec A hk hh z
  have hp := hc.pos z
  have hj := res_sq_int A hk hh z v hv
  have hh' := variance_nonneg hi hj (weighted_int A hk hh z v hv) (he.symm ▸ hp)
  rw [he] at hh'
  change (∫ w, weighted A k h z v w ∂sampleLaw μ)^2/run (pinned A) h k z ≤ _ at hh'
  unfold varCap
  rw [carried_identity A hk hh hc z v hv,Real.norm_of_nonneg
    (mul_nonneg two_pos.le (sub_nonneg.mpr hh'))]
  apply mul_le_mul_of_nonneg_left _ two_pos.le
  refine (sub_le_self _ (div_nonneg (sq_nonneg _) hp.le)).trans ?_
  have he' := norm_integral_le_of_norm_le (f := fun w => residual A k h z v w^2)
    ((envelope_moment A 4).const_mul _) (res_sq_bound A hk hh z v hv)
  rw [integral_const_mul] at he'
  exact (le_abs_self _).trans he'

theorem run_zero (hk : Control k L) (z : Pose) :
    Tendsto (fun h => run (pinned A) h k z) (𝓝[>] 0) (𝓝 (k z)) := by
  have hd := mean_inc A z (d₁ hk.smooth) (fun x => (hk.jet x).fst) (fun x => (hk.jet x).val) hk.per
  have hh := (hd.mul sigma_limit).add_const (k z)
  rw [zero_mul,zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h h'
  rw [div_mul_cancel₀ _ (sigma_pos h').ne',sub_add_cancel]

theorem carried_limit (hk : Control k L) (hc : ∀ h, 0 < h → ∃ C, Control (run (pinned A) h k) C)
    (z v : Pose) (hv : ‖v‖ ≤ 1) :
    Tendsto (fun h => carryGap A k h z v) (𝓝[>] 0) (𝓝 (2*tangentCost k z v)) := by
  obtain ⟨ha,hb⟩ := carried_moments A hk z v hv
  have he := (hb.sub ((ha.pow 2).div (run_zero A hk z) (hk.pos z).ne')).const_mul 2
  rw [zero_pow (by norm_num : 2 ≠ 0),zero_div,sub_zero] at he
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  obtain ⟨_,h'⟩ := hc h hh
  exact (carried_identity A hk hh h' z v hv).symm

end Regularity
end Sew
end Lift
end Vision
end BridgeSpectrum
