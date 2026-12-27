import ProfileTrial

/-! Fubini on the original midpoint probability with its exact normalizing denominator. -/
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
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (B : PinnedGaussian μ)
    {t d : ℝ}
variable {C : ℝ} (g : Shape C) {h : Twice B}

def denom {K : Kernel Pose} (p : Parameters K) :=
  (K.normalizer p.T origin (target p.angle)).toReal

theorem denom_pos {K : Kernel Pose} (p : Parameters K) : 0 < denom p :=
  ENNReal.toReal_pos (K.norm_pos p.time _ _) (K.norm_finite p.time _ _)

variable (p : Parameters (explicitKernel B h))

theorem fee_identity :
    massUnit p.T * denom p * trialCost g p =
      (∫⁻ x in Ico 0 π, fee B g p.T p.tilt x).toReal := by
  let K := explicitKernel B h
  let W := K.weight p.T origin (target p.angle)
  let f := fun z : Pose => (phaseSlope g p.T p.tilt z.2.2)^2
  let N := K.normalizer p.T origin (target p.angle)
  have hm : Measurable W := K.weight_measurable p.time _ _
  have hf : Measurable f := (((phaseSlope_cont g _ _).comp
    (continuous_snd.comp continuous_snd)).pow 2).measurable
  have hN : 0 < N.toReal := denom_pos p
  have he : trialCost g p = (N⁻¹ * ∫⁻ z, W z * ENNReal.ofReal (f z) ∂base).toReal := by
    change (∫ z, f z ∂N⁻¹ • base.withDensity W) = _
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z => sq_nonneg _)
      hf.aestronglyMeasurable,lintegral_smul_measure,smul_eq_mul,
      lintegral_withDensity_eq_lintegral_mul _ hm hf.ennreal_ofReal]
    rfl
  have hx : (∫⁻ x in Ico 0 π, fee B g p.T p.tilt x) =
      ENNReal.ofReal (massUnit p.T) * ∫⁻ z, W z * ENNReal.ofReal (f z) ∂base := by
    rw [change_chart (hm.mul hf.ennreal_ofReal),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr
    intro x
    have hz (q : Point) : W (pose q x) = series B p.T 0 x q * series B p.T p.angle x q := by
      change transition B (p.T/2) (target 0) (pose q x) *
        transition B (p.T/2) (target p.angle) (pose q x) = _
      rw [series_chart,series_chart]
    simp only [hz,show ∀ q, f (pose q x) = (phaseSlope g p.T p.tilt x)^2 from fun _ => rfl]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,← mul_assoc]
    rfl
  rw [hx,he,ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (unit_pos p.time).le]
  change massUnit p.T*N.toReal*(N.toReal⁻¹*_) = _
  field_simp; ring

theorem cost_cap {R : ℝ} (hC : 0 < C) (hr : |p.tilt| ≤ R)
    (hc : covered B g p.T p.tilt (2*(g.N+R)+R)) :
    massUnit p.T * denom p * trialCost g p ≤ 2*C*p.T := by
  rw [fee_identity B g p]
  have := p.time
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (fee_budget B g hC p.time hr hc)).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

def factor (t r : ℝ) := exp (-(t*r^2)) * Rotating.K (moveAngle t r)

theorem gate_factor {K : Kernel Pose} (q : Parameters K) :
    massUnit q.T * denom q * q.T * q.data.gate = factor q.T q.tilt := by
  have ht := q.time
  have hp := denom_pos q
  have hh : exp ((π/2)^2/q.T)*exp (-(q.angle^2+(π/2+q.T*q.tilt)^2)/(2*q.T)) =
      exp (-(q.T*q.tilt^2)) := by
    rw [← exp_add]
    congr 1
    unfold Parameters.angle
    field_simp; ring
  change (π*q.T^2*exp ((π/2)^2/q.T))*denom q*q.T*
    (1/(π*q.T^2*denom q)/q.T * exp (-(q.angle^2+(π/2+q.T*q.tilt)^2)/(2*q.T)) *
      Rotating.K q.angle) = exp (-(q.T*q.tilt^2))*Rotating.K q.angle
  rw [← hh]; field_simp; ring

theorem budget_trial {R : ℝ} (hC : 0 < C) (hr : |p.tilt| ≤ R)
    (hs : 2*p.T*(g.N+R) ≤ 1/2) (hp : |p.angle-π/2| ≤ 1/4)
    (hc : covered B g p.T p.tilt (2*(g.N+R)+R)) {u : ℝ}
    (hu : 2*C ≤ u * factor p.T p.tilt) :
    trialAt rfl (smooth_explicit B h) p u := by
  obtain ⟨f,hf,he⟩ := trial_closed g p rfl (smooth_explicit B h) hr hs hp
  refine ⟨f,hf,?_⟩
  have ht := p.time
  have hd := denom_pos p
  have hm := unit_pos ht
  apply le_of_mul_le_mul_left _ (show 0 < massUnit p.T*denom p*p.T^2 by positivity)
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left he (mul_pos hm hd).le).trans
    ((cost_cap B g p hC hr hc).trans ?_)
  have h' := mul_le_mul_of_nonneg_right hu ht.le
  rw [← gate_factor p] at h'
  linarith only [h']

end Trial
end Lift
end Vision
end BridgeSpectrum
