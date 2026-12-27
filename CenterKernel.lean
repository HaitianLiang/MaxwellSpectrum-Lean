import FlatWind

/-! Two-sided estimates on the spatial origin with the exact angular action. -/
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

open Radial
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (B : PinnedGaussian μ) {T R r b : ℝ}

def pref (T : ℝ) := (√(π*T))⁻¹ * (1/(π*T))
def coarseFee (R : ℝ) := latticeFee R * (1+8*inverseBound 1 1)

theorem coarseFee_pos (R : ℝ) : 0 < coarseFee R := by
  have := inv_nn
  exact mul_pos (lattice_pos _) (by positivity)

theorem center_floor (ht : 0 < T) (a l : ℝ) :
    ENNReal.ofReal (1/(π*T)) ≤ averaged B T a l (0,0) := by
  have he : ENNReal.ofReal (1/(π*T)) = ∫⁻ _ω, ENNReal.ofReal (1/(π*T)) ∂μ := by simp
  rw [he]
  apply lintegral_mono_ae
  filter_upwards [matrix_good B (half_pos ht) a l] with ω hw
  have hd := det_le hw (unit_trace (leg_continuous B (T/2) a l ω))
  have hh := hw.2.2
  have hb : √(matrix (T/2) a l (B.path ω)).det ≤ 1 := sqrt_le_one.mpr hd
  simp only [plane,spatial,quadratic,show (0:ℝ)^2 = 0 by norm_num,mul_zero,zero_mul,sub_zero,add_zero,neg_zero,zero_div,
    exp_zero,ENNReal.ofReal_one,mul_one]
  exact ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (by positivity : 0 < π*T*√(matrix (T/2) a l (B.path ω)).det)
    (mul_le_of_le_one_right (by positivity) hb))

theorem center_roof (hB : BridgeLaw B) (ht : 0 < T) (hu : T ≤ 1) (a l : ℝ) :
    averaged B T a l (0,0) ≤ ENNReal.ofReal (1/(π*T)*((1+8*inverseBound 1 1)/T)) := by
  refine (center_plus B hB ht a l).trans ?_
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 1/(π*T))]
  apply mul_le_mul_left'
  rw [← ENNReal.ofReal_one,← ENNReal.ofReal_add zero_le_one (integral_nonneg (inverse_nn B _ _ _ _))]
  apply ENNReal.ofReal_le_ofReal
  have hm := scaled_moment B hB (half_pos ht) (by linarith) a l 1
  rw [pow_one] at hm
  exact (le_div_iff₀ ht).mpr (by linarith)

theorem center_lower (hB : Twice B) (ht : 0 < T) (a x : ℝ) :
    pref T * exp (-(x-a)^2/T) ≤ (series B T a x (0,0)).toReal := by
  have hh : series B T a x (0,0) ≠ ⊤ := by
    rw [← series_chart]
    exact transition_finite B hB (half_pos ht) _ _
  have hm : kernel1 T (x-a)*ENNReal.ofReal (1/(π*T)) ≤ series B T a x (0,0) := by
    apply le_trans (mul_le_mul_left' (center_floor B ht a (x-a)) _)
    simpa [winding,single] using (ENNReal.le_tsum
      (f := fun j => single B T a (winding (x-a) j) (0,0)) (0:ℤ))
  have h := ENNReal.toReal_mono hh hm
  rw [ENNReal.toReal_mul,kernel1,ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal (by positivity)] at h
  exact (le_of_eq (by unfold pref; ring)).trans h

theorem center_upper (hB : BridgeLaw B) (ht : 0 < T) (hu : T ≤ 1)
    (hr : |r| ≤ R) (hb : |b| ≤ π/2) (a x : ℝ) (hx : x-a = b+T*r) :
    (series B T a x (0,0)).toReal ≤
      (pref T * exp (-(x-a)^2/T)) * (coarseFee R/T) := by
  have h : series B T a x (0,0) ≤ ENNReal.ofReal
      ((pref T * exp (-(x-a)^2/T)) * (coarseFee R/T)) := by
    calc
      _ ≤ (∑' j : ℤ, kernel1 T (winding (x-a) j)) *
          ENNReal.ofReal (1/(π*T)*((1+8*inverseBound 1 1)/T)) := by
        rw [← ENNReal.tsum_mul_right]
        exact ENNReal.tsum_le_tsum fun j => mul_le_mul_left' (center_roof B hB ht hu a _) _
      _ ≤ _ := by
        rw [hx]
        apply le_trans (mul_le_mul_right' (shifted_sum ht hu hr hb) _)
        have := lattice_pos R
        rw [← ENNReal.ofReal_mul (by positivity)]
        apply le_of_eq
        congr 1
        unfold pref coarseFee
        ring
  have := coarseFee_pos R
  have h₁ : 0 < pref T := by unfold pref; positivity
  simpa only [ENNReal.toReal_ofReal (by positivity :
    0 ≤ (pref T * exp (-(x-a)^2/T)) * (coarseFee R/T))] using ENNReal.toReal_mono ENNReal.ofReal_ne_top h

end Trial
end Lift
end Vision
end BridgeSpectrum
