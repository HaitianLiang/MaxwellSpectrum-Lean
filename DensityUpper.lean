import ScaledMoments
import DensityLower

/-! Uniform small-time upper envelope and log-oscillation control. -/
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
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (B : PinnedGaussian μ)
variable [IsProbabilityMeasure μ]

theorem center_plus (hB : BridgeLaw B) {T : ℝ} (ht : 0 < T) (a l : ℝ) :
    averaged B T a l (0,0) ≤ ENNReal.ofReal (1/(π*T)) *
      (1 + ENNReal.ofReal ((∫ ω, inverseD B (T/2) a l 1 ω ∂μ))) := by
  have he := ofReal_integral_eq_lintegral_ofReal (inverse_integrable B hB (half_pos ht) a l 1)
    (Eventually.of_forall (inverse_nn B (T/2) a l 1))
  rw [he]
  let g := fun ω => ENNReal.ofReal (inverseD B (T/2) a l 1 ω)
  have hg : Measurable g := (inverse_meas B _ _ _ _).ennreal_ofReal
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal (1/(π*T)) * (1+g ω) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [matrix_good B (half_pos ht) a l] with ω hw
      have hi : 0 ≤ (matrix (T/2) a l (B.path ω)).det⁻¹ := inv_nonneg.mpr hw.2.2.le
      have he := ENNReal.ofReal_le_ofReal (amp_bound hw.2.2 ht)
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add zero_le_one hi,
        ENNReal.ofReal_one] at he
      simpa [plane,spatial,quadratic,g,inverseD] using he
    _ ≤ _ := by
      rw [lintegral_const_mul _ (measurable_const.add hg),lintegral_add_left measurable_const,
        lintegral_const,measure_univ,mul_one]


def freqFactor := exp (((2*π)^2+4)/2) * ∑' n : ℤ, exp (-|(n:ℝ)|)

theorem freq_pos : 0 < freqFactor := by
  have hs : Summable (fun n : ℤ => exp (-|(n:ℝ)|)) := by simpa using weighted_sum 0
  exact mul_pos (exp_pos _) (hs.tsum_pos (fun n => (exp_pos _).le) 0 (exp_pos _))

theorem kernel_sum {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (d : ℝ) :
    (∑' n : ℤ, kernel1 (2*t) (winding d n)) ≤ ENNReal.ofReal ((√(π*(2*t)))⁻¹ * freqFactor) := by
  obtain ⟨j,hl,hr⟩ := band_choice d
  let b := winding d j
  let C := ((2*π)^2+4)/2
  have hs : Summable (fun n : ℤ => exp (-|(n:ℝ)|)) := by simpa using weighted_sum 0
  have hb : b^2 ≤ (2*π)^2 := pow_le_pow_left₀ (pi_pos.le.trans hl) hr _
  have hn (n : ℤ) : -(winding b n)^2/(2*t) ≤ C + -|(n:ℝ)| := by
    calc
      _ ≤ -(winding b n)^2/2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ) < 2)]
        nlinarith [mul_le_mul_of_nonneg_left ht' (sq_nonneg (winding b n))]
      _ ≤ _ := by
        unfold winding C
        have h : 1 ≤ π^2 := by nlinarith [Real.pi_gt_three]
        have h' := mul_le_mul_of_nonneg_left h (sq_nonneg (n:ℝ))
        nlinarith only [h',hb,sq_nonneg (2*b+n*π),sq_abs (n:ℝ),
          sq_nonneg (4-|(n:ℝ)|),sq_nonneg (n:ℝ)]
  have hw (n : ℤ) : winding d (n+j) = winding b n := by
    unfold b winding; push_cast; ring
  rw [← (Equiv.addRight j).tsum_eq (fun n => kernel1 (2*t) (winding d n)),freqFactor,
      ← tsum_mul_left,← tsum_mul_left,ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
        ((hs.mul_left (exp C)).mul_left (√(π*(2*t)))⁻¹)]
  refine ENNReal.tsum_le_tsum fun n => ?_
  change kernel1 (2*t) (winding d (n+j)) ≤ _
  rw [hw]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    ((exp_le_exp.mpr (hn n)).trans (exp_add _ _).le) (by positivity))

def peakFactor := freqFactor * (1+4*inverseBound 1 1)
theorem inv_nn : 0 ≤ inverseBound 1 1 :=
  add_nonneg (bound_pos zero_lt_one _ _).le (tsum_nonneg (fun k => (seq_pos zero_lt_one 1 k).le))

theorem peak_pos : 0 < peakFactor := by
  have := inv_nn
  exact mul_pos freq_pos (by positivity)

theorem upper_envelope (hB : BridgeLaw B) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (a : ℝ) (z : Pose) :
    profile B t a z ≤ baseFactor t * (peakFactor / t) := by
  have hc := inv_nn
  let C := (1+4*inverseBound 1 1)/t
  have hC : 0 < C := by unfold C; positivity
  have hp : 0 < baseFactor t := by unfold baseFactor; positivity
  have h (l : ℝ) : averaged B (2*t) a l (0,0) ≤ ENNReal.ofReal (1/(π*(2*t))*C) := by
    refine (center_plus B hB (by positivity) a l).trans ?_
    rw [mul_div_cancel_left₀ t (by norm_num : (2:ℝ) ≠ 0),
      ENNReal.ofReal_mul (by positivity : 0 ≤ 1/(π*(2*t)))]
    apply mul_le_mul_left'
    rw [← ENNReal.ofReal_one,← ENNReal.ofReal_add zero_le_one (integral_nonneg (inverse_nn B _ _ _ _))]
    apply ENNReal.ofReal_le_ofReal
    have hm := scaled_moment B hB ht ht' a l 1
    rw [pow_one] at hm
    exact (le_div_iff₀ ht).mpr (by linarith)
  have he : series B (2*t) a z.2.2 (z.1,z.2.1) ≤ ENNReal.ofReal (baseFactor t * (peakFactor / t)) := by
    refine (peak_bound B (by positivity) _ _ _).trans ?_
    calc
      _ ≤ (∑' n : ℤ, kernel1 (2*t) (winding (z.2.2-a) n)) *
          ENNReal.ofReal (1/(π*(2*t))*C) := by
        rw [← ENNReal.tsum_mul_right]
        exact ENNReal.tsum_le_tsum fun n => mul_le_mul_left' (h _) _
      _ ≤ ENNReal.ofReal ((√(π*(2*t)))⁻¹ * freqFactor) * ENNReal.ofReal (1/(π*(2*t))*C) :=
        mul_le_mul_right' (kernel_sum ht ht' _) _
      _ = _ := by
        have := freq_pos
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        unfold baseFactor C peakFactor
        ring
  have := peak_pos
  simpa only [profile,ENNReal.toReal_ofReal (by positivity : 0 ≤ baseFactor t * (peakFactor/t))]
    using ENNReal.toReal_mono ENNReal.ofReal_ne_top he

end Regularity

end Sew

end Lift
end Vision
end BridgeSpectrum

