import CriticalLayer

/-! Exact cancellation of the two exponential scales for the normalized midpoint. -/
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

def barrier (T : ℝ) := exp (π^2/(8*T))
def layerCost (C : ℝ) := 12*√2*C*freqFactor/√π

theorem layerCost_pos {C : ℝ} (h : 0 < C) : 0 < layerCost C := by
  have := freq_pos
  unfold layerCost; positivity

theorem weight_eq (T : ℝ) : weightAt T = T*√(2*π*T)*barrier T := by
  rw [weightAt,massScale,gaussian,div_eq_mul_inv,← Real.exp_neg,neg_div,neg_neg,
    show (π/2)^2/(2*T) = π^2/(8*T) by ring]
  rfl

theorem scale_layer {T : ℝ} (ht : 0 < T) (C : ℝ) :
    sliceCost T C * (6*T) * weightAt T * barrier T = layerCost C * √T := by
  have he : barrier (T/2) = barrier T ^ 2 := by
    rw [pow_two (barrier T),barrier,barrier,← exp_add]; congr 1; ring
  have hb : 0 < barrier T := exp_pos _
  rw [sliceCost,layerCost,weight_eq,weight_eq,he,
    show 2*π*(T/2) = π*T by ring,show 2*π*T = 2*(π*T) by ring,
    sqrt_mul (by norm_num : (0:ℝ) ≤ 2),sqrt_mul pi_pos.le]
  field_simp
  ring_nf
  rw [show (√T)^3 = T * √T by rw [pow_succ,sq_sqrt ht.le]]
  ring

theorem power_eq {T : ℝ} (ht : 0 < T) :
    T ^ ((3:ℝ)/2) = T * √T := by
  rw [sqrt_eq_rpow,show (3:ℝ)/2 = 1 + 1/2 by norm_num,Real.rpow_add ht,rpow_one]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  (B : PinnedGaussian μ) {h : Twice B} (p : Parameters (explicitKernel B h))

theorem layer_scale (hB : BridgeLaw B) {C R : ℝ} (hu : p.T ≤ 1) (hr : |p.tilt| ≤ R) (hC : 0 < C)
    (hc : ∀ u ∈ Icc (-(2*(1+R))) (2*(1+R)), centerMass B (p.T/2) u ≤ C) :
    p.law.real (thin p.T) * centerMass B p.T p.tilt * barrier p.T ≤ layerCost C * √p.T := by
  let K := explicitKernel B h
  have ht := p.time
  have hN : 0 < (K.normalizer p.T origin (target p.angle)).toReal :=
    ENNReal.toReal_pos (K.norm_pos ht _ _) (K.norm_finite ht _ _)
  have he : centerMass B p.T p.tilt = weightAt p.T * (K.normalizer p.T origin (target p.angle)).toReal := by
    have hh : K.normalizer p.T origin (target p.angle) = transition B p.T origin (target p.angle) :=
      convolution_center B hB ht p.angle
    rw [hh]; rfl
  rw [← scale_layer ht C,he,Parameters.law,Kernel.real_mass _ ht _ _ (thin_meas _)]
  let W := (∫⁻ z in thin p.T, K.weight p.T origin (target p.angle) z ∂K.vol).toReal
  let N := (K.normalizer p.T origin (target p.angle)).toReal
  change W/N * (weightAt p.T * N) * barrier p.T ≤ _
  have hn : N ≠ 0 := hN.ne'
  rw [mul_left_comm (W/N),div_mul_cancel₀ _ hn,mul_comm (weightAt p.T)]
  have hw : W ≤ sliceCost p.T C * (6*p.T) := moving_weight B hB h ht hu hr hC hc
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw (weight_pos ht).le) (exp_pos _).le

end Trial
end Lift
end Vision
end BridgeSpectrum
