import CriticalGap

/-! Exact normalization and positive limiting value of the scaled gate coefficient. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
namespace Trial
open Pair
open Sew Sew.Regularity
open scoped ENNReal

open Pair.Rotating
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (B : PinnedGaussian μ) {h : Twice B}

theorem gate_identity (hB : BridgeLaw B) (p : Parameters (explicitKernel B h)) :
    Pair.magnify p.T * centerMass B p.T p.tilt * p.data.gate =
      √(2*π)/π * exp (-(p.T*p.tilt^2)) * Rotating.K p.angle := by
  let K := explicitKernel B h
  have ht := p.time
  let N := (K.normalizer p.T origin (target p.angle)).toReal
  have hN : 0 < N := ENNReal.toReal_pos (K.norm_pos ht _ _) (K.norm_finite ht _ _)
  have he : centerMass B p.T p.tilt = weightAt p.T * N := by
    have hh : K.normalizer p.T origin (target p.angle) = transition B p.T origin (target p.angle) :=
      convolution_center B hB ht p.angle
    unfold N
    rw [hh]; rfl
  have hE : exp (-(p.angle^2+(π/2+p.T*p.tilt)^2)/(2*p.T)) =
      exp (-(p.T*p.tilt^2)) / (barrier p.T)^2 := by
    rw [barrier,pow_two (exp _),← exp_add,← exp_sub]; congr 1
    unfold Parameters.angle; field_simp; ring
  rw [he,weight_eq]
  change (p.T^((3:ℝ)/2)*barrier p.T)*(p.T*√(2*π*p.T)*barrier p.T*N)*
    (1/(π*p.T^2*N)/p.T * exp (-(p.angle^2+(π/2+p.T*p.tilt)^2)/(2*p.T)) * Rotating.K p.angle) = _
  have hb : 0 < barrier p.T := exp_pos _
  rw [hE,power_eq ht,sqrt_mul (by positivity : 0 ≤ 2*π)]
  field_simp
  ring_nf
  rw [sq_sqrt ht.le]
  ring

def gateScale := √(2*π)/π * (Pair.prK+Pair.prK)
theorem gateScale_pos : 0 < gateScale := by
  have := prD_pos
  unfold gateScale Pair.prK; positivity

variable {ι : Type*} {l : Filter ι} {ρ : ℝ} (p : ι → Parameters (explicitKernel B h))

theorem gate_convergence (hB : BridgeLaw B)
    (ht : Tendsto (fun i => (p i).T) l (𝓝[>] 0)) (hr : Tendsto (fun i => (p i).tilt) l (𝓝 ρ)) :
    Tendsto (fun i => Pair.magnify (p i).T * centerMass B (p i).T (p i).tilt * (p i).data.gate)
      l (𝓝 gateScale) := by
  have hd : Tendsto (fun i => (p i).angle) l (𝓝 (π/2)) := angle_limit ht hr
  have he := (((tendsto_nhdsWithin_iff.mp ht).1.mul (hr.pow 2)).neg.rexp).const_mul (√(2*π)/π)
  rw [zero_mul,neg_zero,exp_zero,mul_one] at he
  exact (he.mul (gates_limit.comp hd)).congr' (Eventually.of_forall fun i =>
    (gate_identity B hB _).symm)

theorem gate_limit (hB : BridgeLaw B) [l.IsCountablyGenerated]
    (ht : Tendsto (fun i => (p i).T) l (𝓝[>] 0)) (hr : Tendsto (fun i => (p i).tilt) l (𝓝 ρ)) :
    Tendsto (fun i => Pair.magnify (p i).T * (p i).data.gate) l (𝓝 (gateScale/centerLimit ρ)) := by
  have hc := center_limit B hB ht hr
  refine ((gate_convergence B p hB ht hr).div hc (center_pos ρ).ne').congr' ?_
  filter_upwards [hc.eventually_ne (center_pos ρ).ne'] with i hi
  simp only [Pi.div_apply]
  rw [mul_right_comm, mul_div_cancel_right₀ _ hi]

theorem moving_trial_bound {t J D M N L : ℝ} (ht : 0 < t) (hN : 0 ≤ N)
    (hj : J ≤ (D/t)^2 * M) (hm : M*N*barrier t ≤ L * √t) :
    Pair.magnify t*N*J ≤ D^2*L := by
  have hb : 0 < barrier t := exp_pos _
  change t^((3:ℝ)/2) * barrier t*N*J ≤ _
  rw [power_eq ht]
  calc
    _ ≤ t*√t*barrier t*N*((D/t)^2*M) := mul_le_mul_of_nonneg_left hj (by positivity)
    _ = D^2/√t * (M*N*barrier t) := by
      field_simp
      ring_nf
      rw [sq_sqrt ht.le]
      ring
    _ ≤ D^2/√t * (L * √t) := mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by field_simp; ring

theorem gate_trial (hB : BridgeLaw B) [l.IsCountablyGenerated]
    (ht : Tendsto (fun i => (p i).T) l (𝓝[>] 0)) (hr : Tendsto (fun i => (p i).tilt) l (𝓝 ρ)) :
    let F := fun i => frame rfl (smooth_explicit B h) (p i)
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l, ∃ u : (F i).domain,
      Plateau (p i) ((F i).evaluation u) ∧
      (∑ j, ‖(F i).derivative j u‖^2) ≤ C*(p i).data.gate := by
  obtain ⟨L,hL,hl⟩ := layer_order B p hB ht hr
  obtain ⟨D,_,htrial⟩ := trial rfl (smooth_explicit B h)
  have hg := gate_convergence B p hB ht hr
  have hn := center_limit B hB ht hr
  have hG := gateScale_pos
  let C := (D^2*L+1)/(gateScale/2)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [hl,close_angle (angle_limit ht hr),
    (tendsto_nhdsWithin_iff.mp ht).1.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    hg.eventually (lt_mem_nhds (half_lt_self hG)),hn.eventually (lt_mem_nhds (center_pos ρ))]
    with i hi hd hu hv hpos
  obtain ⟨u,hf,he⟩ := htrial (p i) (hd.trans (by norm_num)) _ (p i).time hu.le
  refine ⟨u,hf,?_⟩
  have hm : 0 < Pair.magnify (p i).T := by have := (p i).time; unfold Pair.magnify; positivity
  apply le_of_mul_le_mul_left _ (mul_pos hm hpos)
  have hc : C*(gateScale/2) = D^2*L+1 := div_mul_cancel₀ _ (by positivity)
  refine (moving_trial_bound (p i).time hpos.le he hi).trans ?_
  linarith only [hc,mul_le_mul_of_nonneg_left hv.le hC.le]

end Trial
end Lift
end Vision
end BridgeSpectrum
