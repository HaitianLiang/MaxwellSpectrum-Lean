import ItoChart

/-! The conditional interior law at every split and endpoint, including the two equal legs. -/
noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal
namespace BridgeSpectrum
namespace Vision
namespace Lift
namespace Sew
namespace SpatialIto

open Pair.Rotating Regularity

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  (A : Wiener μ) {s t : ℝ}

def via (s t : ℝ) (z y x : Pose) : ℝ≥0∞ :=
  transition (pinned A) s z x * transition (pinned A) t x y

def conditional (s t : ℝ) (z y : Pose) : Measure Pose :=
  (transition (pinned A) (s+t) z y)⁻¹ • base.withDensity (via A s t z y)

theorem via_joint (s : ℝ) (ht : 0 < t) (z : Pose) :
    Measurable (Function.uncurry (via A s t z)) :=
  by
    have h : Measurable (fun p : Pose × Pose => transition (pinned A) s z p.2) :=
      (transition_meas (pinned A) s z).comp measurable_snd
    simpa only [via,Function.uncurry,Function.comp_def,Prod.swap] using
      h.mul ((transition_joint (pinned A) (pinned_law A) ht).comp measurable_swap)

theorem via_meas (s : ℝ) (ht : 0 < t) (z y : Pose) : Measurable (via A s t z y) :=
  by
    simpa only [Function.uncurry,Function.comp_def,id_eq] using
      (via_joint A s ht z).comp ((measurable_const (a := y)).prodMk measurable_id)

theorem conditional_probability (hs : 0 < s) (ht : 0 < t) (z y : Pose) :
    IsProbabilityMeasure (conditional A s t z y) := by
  have he := transition_all _ (pinned_law A) (add_pos hs ht) z y
  constructor
  rw [conditional,Measure.smul_apply,smul_eq_mul,withDensity_apply _ MeasurableSet.univ,
    setLIntegral_univ]
  unfold via
  rw [chapman_kolmogorov _ (pinned_law A) hs ht,ENNReal.inv_mul_cancel he.1.ne' he.2.ne]

theorem weighted_meas (s : ℝ) (ht : 0 < t) (z : Pose) {F : Pose × Pose → ℝ≥0∞}
    (hF : Measurable F) :
    Measurable (fun y => ∫⁻ x, F (x,y) ∂conditional A s t z y) := by
  haveI : SFinite base := by unfold base; infer_instance
  have h (y : Pose) : Measurable (fun x => F (x,y)) :=
    hF.comp (measurable_id.prodMk measurable_const)
  simp only [conditional,lintegral_smul_measure,smul_eq_mul,
    lintegral_withDensity_eq_lintegral_mul _ (via_meas A s ht z _) (h _),Pi.mul_apply]
  exact (transition_meas _ _ _).inv.mul
    (((via_joint A s ht z).mul (hF.comp measurable_swap)).lintegral_prod_right')

theorem conditional_meas (s : ℝ) (ht : 0 < t) (z : Pose) : Measurable (conditional A s t z) := by
  apply Measure.measurable_of_measurable_coe
  intro S hS
  have h := weighted_meas A s ht z (F := fun p => S.indicator (fun _ => 1) p.1)
    ((measurable_const.indicator hS).comp measurable_fst)
  simpa [lintegral_indicator hS] using h

theorem cancellation (hs : 0 < s) (ht : 0 < t) (z y : Pose) {g : Pose → ℝ≥0∞}
    (hg : Measurable g) :
    transition (pinned A) (s+t) z y * (∫⁻ x, g x ∂conditional A s t z y) =
      ∫⁻ x, via A s t z y x * g x ∂base := by
  have he := transition_all _ (pinned_law A) (add_pos hs ht) z y
  rw [conditional,lintegral_smul_measure,smul_eq_mul,← mul_assoc,
    ENNReal.mul_inv_cancel he.1.ne' he.2.ne,one_mul,
    lintegral_withDensity_eq_lintegral_mul _ (via_meas A s ht z y) hg]
  rfl

theorem equal_legs (ht : 0 < t) (d : ℝ) :
    conditional A (t/2) (t/2) origin (target d) = law (pinned A) t d := by
  rw [conditional,add_halves,law,two_leg _ (pinned_law A) ht]
  have he : via A (t/2) (t/2) origin (target d) = fun x =>
      transition (pinned A) (t/2) origin x * transition (pinned A) (t/2) (target d) x := by
    funext x
    rw [via,transition_symm _ (pinned_law A) (half_pos ht) x (target d)]
  rw [he]
  rfl

end SpatialIto
end Sew
end Lift
end Vision
end BridgeSpectrum
