import ItoPlane

/-! Independent angular and spatial Wiener drivers, conditional covariance and transition identity. -/
noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal
namespace BridgeSpectrum
namespace Vision
namespace Lift
namespace Sew
namespace SpatialIto

open Pair.Rotating Regularity
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (A : Wiener μ)

def carrier (t a : ℝ) (g : ℝ → ℝ) (hc : Continuous g) (hb : ∀ s, |g s| ≤ 1) : Input Ω where
  F ω s := √t * g (theta t a (A.W ω) s)
  joint := measurable_const.mul (hc.measurable.comp
    (measurable_const.add (measurable_const.mul A.joint)))
  cont ω := continuous_const.mul (hc.comp (continuous_const.add (continuous_const.mul (A.cont ω))))
  C := √t
  bound ω s := by
    rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    exact mul_le_of_le_one_right (sqrt_nonneg _) (hb _)

def east (t a : ℝ) := carrier A t a cos continuous_cos abs_cos_le_one
def north (t a : ℝ) := carrier A t a sin continuous_sin abs_sin_le_one

theorem nonsingular {t : ℝ} (ht : 0 < t) (a : ℝ) :
    ∀ᵐ ω ∂μ, good (covariance (theta t a (A.W ω))) := by
  filter_upwards [ae_all_iff.mpr (fun j : ℤ => halfW_avoid A (j*π/√t))] with ω h
  apply covariance_good (show Continuous (theta t a (A.W ω)) from
    continuous_const.add (continuous_const.mul (A.cont ω)))
  intro hz
  obtain ⟨j,hj⟩ := Real.sin_eq_zero_iff.mp hz
  unfold theta at hj
  rw [A.start] at hj
  apply h j
  rw [eq_div_iff (sqrt_pos.mpr ht).ne']
  linarith only [hj]

theorem projected_variance {t : ℝ} (ht : 0 < t) (a : ℝ) (ω : Ω) (u v : ℝ) :
    (∫ s in unitTime, (u*(east A t a).F ω s + v*(north A t a).F ω s)^2) =
      t*quadratic (covariance (theta t a (A.W ω))) u v := by
  have hc : Continuous (theta t a (A.W ω)) :=
    continuous_const.add (continuous_const.mul (A.cont ω))
  rw [integrate_quad hc,← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun s => ?_
  let φ := theta t a (A.W ω)
  change (u*(√t*cos (φ s)) + v*(√t*sin (φ s)))^2 = t * (u*cos (φ s)+v*sin (φ s))^2
  rw [show u*(√t*cos (φ s)) + v*(√t*sin (φ s)) =
    √t * (u*cos (φ s)+v*sin (φ s)) by ring,mul_pow,Real.sq_sqrt ht.le]

variable [IsProbabilityMeasure μ]

def plane (t a : ℝ) (w : Ω × Ω) : Point :=
  (ito A (east A t a) w,ito A (north A t a) w)

theorem plane_meas (t a : ℝ) : Measurable (plane A t a) :=
  (ito_meas A _).prodMk (ito_meas A _)

theorem plane_law {t : ℝ} (ht : 0 < t) (a : ℝ) :
    ∀ᵐ ω ∂μ, μ.map (fun ξ => plane A t a (ω,ξ)) =
      planar (2*t) (covariance (theta t a (A.W ω))) := by
  filter_upwards [nonsingular A ht a,conditional_normal A (east A t a) (north A t a)]
    with ω hg hn
  haveI := planar_prob (by positivity : 0 < 2*t) hg
  apply proj_ext
  intro u v
  obtain ⟨b,hb,hx⟩ := hn u v
  obtain ⟨c,hc,hy⟩ := factor_gauss ht hg u v
  have he : c = b := NNReal.eq (hc.trans ((projected_variance A ht a ω u v).symm.trans hb.symm))
  have hn' : Measurable (fun ξ => plane A t a (ω,ξ)) :=
    (plane_meas A t a).comp (measurable_const.prodMk measurable_id)
  rw [hy,he,Measure.map_map (by unfold proj; fun_prop) hn']
  exact hx

def endpoint (t : ℝ) (z : Pose) (w : Ω × Ω) : Pose :=
  shiftXY z (pose (plane A t z.2.2 w) (theta t z.2.2 (A.W w.1) 1))

theorem endpoint_meas (t : ℝ) (z : Pose) : Measurable (endpoint A t z) := by
  have h : Measurable (fun w : Ω × Ω => theta t z.2.2 (A.W w.1) 1) :=
    measurable_const.add (measurable_const.mul (A.joint.comp (measurable_fst.prodMk measurable_const)))
  have hq := plane_meas A t z.2.2
  exact (hq.fst.add measurable_const).prodMk ((hq.snd.add measurable_const).prodMk h)

theorem transition_ito {t : ℝ} (ht : 0 < t) (z : Pose) {f : Pose → ℝ≥0∞}
    (hf : Measurable f) (hp : ∀ y, f (translate y) = f y) :
    (∫⁻ y, transition (pinned A) t z y * f y ∂base) =
      ∫⁻ w, f (endpoint A t z w) ∂μ.prod μ := by
  let g := fun y => f (shiftXY z y)
  have hg : Measurable g := hf.comp (show Measurable (shiftXY z) by unfold shiftXY; fun_prop)
  have h : (∫⁻ y, transition (pinned A) t z y * f y ∂base) =
      ∫⁻ y, transition (pinned A) t (target z.2.2) y * g y ∂base := by
    rw [change_chart ((transition_meas _ _ _).mul hf),change_chart ((transition_meas _ _ _).mul hg)]
    apply lintegral_congr
    intro x
    rw [← lintegral_add_right_eq_self (fun q : Point =>
      transition (pinned A) t z (pose q x)*f (pose q x)) (z.1,z.2.1)]
    apply lintegral_congr
    intro q
    simp only [g,shiftXY,transition,target,pose,Prod.fst_add,Prod.snd_add,add_sub_cancel_right,sub_zero]
  rw [h,wiener_endpoint A ht _ hg (fun y => hp (shiftXY z y)),
    lintegral_prod (fun w => f (endpoint A t z w)) (hf.comp (endpoint_meas A t z)).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [plane_law A ht z.2.2] with ω hω
  have hm : Measurable (fun q => g (pose q (theta t z.2.2 (A.W ω) 1))) :=
    hg.comp (by unfold pose; fun_prop)
  have hn : Measurable (fun ξ => plane A t z.2.2 (ω,ξ)) :=
    (plane_meas A t z.2.2).comp (measurable_const.prodMk measurable_id)
  rw [← hω,lintegral_map hm hn]
  rfl

end SpatialIto
end Sew
end Lift
end Vision
end BridgeSpectrum
