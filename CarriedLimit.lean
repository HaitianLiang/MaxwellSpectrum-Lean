import CarriedScore

/-! Limit of the transported score. The linear part in the angular initial direction includes the rotated displacement. -/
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

def Jmap : Pose →L[ℝ] Pose := (-yL).prod (xL.prod 0)
def frozen (k : Pose → ℝ) (z v y : Pose) :=
  √(k y)*(scoreAt k y v-scoreAt k z v)

def response (k : Pose → ℝ) (z v : Pose) : Pose →L[ℝ] ℝ :=
  fderiv ℝ (frozen k z v) z + (v.2.2*√(k z)) •
    ((fderiv ℝ (fun y => log (k y)) z).comp Jmap)

theorem response_apply (k : Pose → ℝ) (z v u : Pose) :
    response k z v u = fderiv ℝ (frozen k z v) z u + v.2.2*S k z (J u) := by
  have he : Jmap u = J u := rfl
  simp only [response,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply,smul_eq_mul,he,S,scoreAt,mul_assoc]

theorem frozen_diff (hk : Control k L) (z v : Pose) : Differentiable ℝ (frozen k z v) :=
  ((d₁ hk.smooth).sqrt fun y => (hk.pos y).ne').mul
    (((d₂ (hk.smooth.log fun y => (hk.pos y).ne')).clm_apply (differentiable_const v)).sub
      (differentiable_const _))

theorem frozen_deriv (hk : Control k L) (z v u : Pose) :
    fderiv ℝ (frozen k z v) z u = √(k z)*hessAt k z u v := by
  have hd := ray_grad (hk.smooth.log fun y => (hk.pos y).ne') z u v
  change HasDerivAt (fun r : ℝ => scoreAt k (z+r • u) v) (hessAt k z u v) 0 at hd
  have he := ((ray_test (d₁ hk.smooth) z u).sqrt (hk.pos _).ne').mul (hd.sub_const (scoreAt k z v))
  simpa using (ray_test (frozen_diff hk z v) z u).unique he

def tangentCost (k : Pose → ℝ) (z v : Pose) :=
  k z*((hessAt k z (direction 0 z) v + v.2.2*scoreAt k z (Y z))^2 +
    hessAt k z (direction 1 z) v ^ 2)

theorem response_sq (hk : Control k L) (z v : Pose) :
    response k z v (direction 0 z)^2 + response k z v (direction 1 z)^2 = tangentCost k z v := by
  have a : J (direction 0 z) = Y z := rfl
  have b : J (direction 1 z) = 0 := by simp [J,direction]
  have e : S k z 0 = 0 := by simp [S,scoreAt]
  rw [response_apply,response_apply,frozen_deriv hk,frozen_deriv hk,a,b,e,S,
    show √(k z)*hessAt k z (direction 0 z) v + v.2.2*(√(k z)*scoreAt k z (Y z)) =
      √(k z)*(hessAt k z (direction 0 z) v+v.2.2*scoreAt k z (Y z)) by ring,
    mul_zero,add_zero,mul_pow,mul_pow (√(k z)),sq_sqrt (hk.pos z).le]
  unfold tangentCost; ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (A : Wiener μ)

theorem residual_limit (hk : Control k L) (z v : Pose) (w : Ω × Point) :
    Tendsto (fun h => residual A k h z v w) (𝓝[>] 0)
      (𝓝 (response k z v (speed A 0 z.2.2 w))) := by
  have he := inc_limit A z w (frozen_diff hk z v z)
  have hc := (speed_cont A z.2.2 w).tendsto.comp to_zero
  have hj := (show Continuous J by unfold J; fun_prop).continuousAt.tendsto.comp hc
  have ha := (hk.S_cont.tendsto _).comp ((draw_limit A z w).prodMk_nhds hj)
  rw [response_apply]
  refine (he.add (ha.const_mul v.2.2)).congr' ?_
  filter_upwards [sigma_limit.eventually (gt_mem_nhds (hk.r_pos z)),self_mem_nhdsWithin] with h hr hh
  have h₀ := (sigma_pos hh).ne'
  unfold residual carried push refScore
  rw [if_pos hr,S_linear]
  simp only [Function.comp_apply,frozen,S,sub_self,mul_zero,sub_zero]
  change _ = (√(k (draw A (2*h) z w))*scoreAt k (draw A (2*h) z w) v +
    sigma h*v.2.2*(√(k (draw A (2*h) z w))*scoreAt k (draw A (2*h) z w) (J (speed A (2*h) z.2.2 w))) -
      scoreAt k z v*√(k (draw A (2*h) z w)))/sigma h
  field_simp; ring

variable [IsProbabilityMeasure μ]

theorem carried_moments (hk : Control k L) (z v : Pose) (hv : ‖v‖ ≤ 1) :
    Tendsto (fun h => ∫ w, weighted A k h z v w ∂sampleLaw μ) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun h => ∫ w, residual A k h z v w ^ 2 ∂sampleLaw μ) (𝓝[>] 0)
      (𝓝 (tangentCost k z v)) := by
  let D := response k z v
  obtain ⟨_,ha,_,hb⟩ := tangent_moments A z D
  have hp : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  constructor
  · have he : (∫ w, √(k z)*D (speed A 0 z.2.2 w) ∂sampleLaw μ) = 0 := by
      rw [integral_const_mul,ha,mul_zero]
    conv_rhs => rw [← he]
    refine tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall fun h => (weighted_meas A hk h z v).aestronglyMeasurable)
      (hp.mono fun _ hh => weighted_bound A hk hh z v hv)
      ((envelope_moment A 2).const_mul _) (Eventually.of_forall fun w => ?_)
    exact (((hk.smooth.continuous.tendsto _).comp (draw_limit A z w)).sqrt).mul (residual_limit A hk z v w)
  · rw [← response_sq hk,← hb]
    exact tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall fun h => ((res_meas A hk h z v).pow_const 2).aestronglyMeasurable)
      (hp.mono fun _ hh => res_sq_bound A hk hh z v hv)
      ((envelope_moment A 4).const_mul _) (Eventually.of_forall fun w => (residual_limit A hk z v w).pow 2)

end Regularity
end Sew
end Lift
end Vision
end BridgeSpectrum
