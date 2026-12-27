import FarLeg

/-! An explicit exponential estimate on the mass of a fixed narrow pair of gate layers. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology ContDiff
namespace BridgeSpectrum
namespace Vision
namespace Lift
namespace Trial
open Pair

open Sew Sew.Regularity
open scoped ENNReal
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (B : PinnedGaussian μ) [IsProbabilityMeasure μ]

theorem peak_pos' {t : ℝ} (ht : 0 < t) (c : ℝ) : 0 < peak t c :=
  mul_pos (mul_pos (base_pos ht) (div_pos peak_pos ht)) (exp_pos _)

theorem layer_weight (hB : BridgeLaw B) {t c d r : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (hc : 0 < c) (hc' : c < π/2) (hd : |cos d| ≤ cos c ^ 2/4) (hr : r ≤ cos c ^ 2/2) :
    (∫⁻ z in thin r, transition B t origin z * transition B t (target d) z ∂base).toReal ≤
      2*peak t c := by
  let P := ENNReal.ofReal (peak t c)
  have h : (∫⁻ z in thin r, transition B t origin z * transition B t (target d) z ∂base) ≤ P + P := by
    calc
      _ ≤ ∫⁻ z in thin r, P*transition B t (target d) z + P*transition B t origin z ∂base := by
        refine setLIntegral_mono' (thin_meas _) ?_
        intro z hz
        rcases one_far hc hc' hd hr hz with h|h
        · exact le_add_right (mul_le_mul_right' (far_peak B hB ht ht' hc 0 _ h _) _)
        · rw [mul_comm (transition B t origin z)]
          exact le_add_left (mul_le_mul_right' (far_peak B hB ht ht' hc d _ h _) _)
      _ ≤ ∫⁻ z, P*transition B t (target d) z + P*transition B t origin z ∂base :=
        setLIntegral_le_lintegral _ _
      _ = P + P := by
        rw [lintegral_add_left (measurable_const.mul (transition_meas B t _)),
          lintegral_const_mul _ (transition_meas B t _),lintegral_const_mul _ (transition_meas B t _),
          transition_unit B ht,transition_unit B ht,mul_one]
  have hp : P ≠ ⊤ := ENNReal.ofReal_ne_top
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hp,hp⟩) h).trans ?_
  rw [ENNReal.toReal_add hp hp,show P.toReal = peak t c from ENNReal.toReal_ofReal (peak_pos' ht c).le,two_mul]

def amplitudeCost (c : ℝ) := 4*√2*peakFactor/π * exp (c^2/2)

theorem amp_pos (c : ℝ) : 0 < amplitudeCost c := by
  have := peak_pos
  unfold amplitudeCost; positivity

theorem scale_identity {t : ℝ} (ht : 0 < t) (d c : ℝ) :
    (2*peak (t/2) c) * (t*√(2*π*t)/gaussian t d) =
    amplitudeCost c * (t⁻¹ * exp (-(c^2-d^2/2)/t)) := by
  unfold peak baseFactor damp amplitudeCost gaussian
  rw [show 2*(t/2)=t by ring,show 2*π*t=2*(π*t) by ring,
    sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  have e : exp (c^2/2-c^2/t) =
      exp (c^2/2)*exp (-(c^2-d^2/2)/t)*exp (-(d^2)/(2*t)) := by
    rw [← exp_add,← exp_add]
    congr 1
    ring
  rw [e]
  have hs : 0 < √(π*t) := by positivity
  field_simp
  ring

theorem layer_mass (hB : BridgeLaw B) {h : Twice B} (p : Parameters (explicitKernel B h))
    {c r : ℝ} (ht : p.T ≤ 1) (hc : 0 < c) (hc' : c < π/2)
    (hd : |cos p.angle| ≤ cos c ^ 2/4) (hr : r ≤ cos c ^ 2/2) :
    p.law.real (thin r) * normalization p ≤
      amplitudeCost c * (p.T⁻¹ * exp (-(c^2-p.angle^2/2)/p.T)) := by
  let K := explicitKernel B h
  have ht' := p.time
  have hN : 0 < (K.normalizer p.T origin (target p.angle)).toReal :=
    ENNReal.toReal_pos (K.norm_pos ht' _ _) (K.norm_finite ht' _ _)
  rw [← scale_identity ht' p.angle c,Parameters.law,Kernel.real_mass _ ht' _ _ (thin_meas _),normalization]
  have he := layer_weight B hB (half_pos ht') (by linarith) hc hc' hd hr
  let W := (∫⁻ z in thin r, K.weight p.T origin (target p.angle) z ∂K.vol).toReal
  let N := (K.normalizer p.T origin (target p.angle)).toReal
  change W / N * (p.T * √(2*π*p.T) * N / gaussian p.T p.angle) ≤ _
  have h₁ : W ≤ 2*peak (p.T/2) c := he
  rw [show W / N * (p.T * √(2*π*p.T) * N / gaussian p.T p.angle) =
    W * (p.T * √(2*π*p.T) / gaussian p.T p.angle) by
      have hn : N ≠ 0 := hN.ne'
      rw [← mul_div_assoc, ← mul_assoc, mul_right_comm (W/N), div_mul_cancel₀ _ hn, mul_div_assoc]]
  exact mul_le_mul_of_nonneg_right h₁ (by unfold gaussian; positivity)

end Trial
end Lift
end Vision
end BridgeSpectrum

