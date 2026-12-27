import DensityUpper
import RegularLimit

/-! Global logarithmic oscillation at the heat interpolation scale, with no local compactness or parametrix hypothesis. -/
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
def ceiling (t : ℝ) := baseFactor t * (8*peakFactor/t)
def entropyCost := 8192*peakFactor + ((2*π)^2 + 2048)

theorem base_pos {t : ℝ} (ht : 0 < t) : 0 < baseFactor t := by unfold baseFactor; positivity

theorem ceiling_pos {t : ℝ} (ht : 0 < t) : 0 < ceiling t := by
  have := peak_pos
  exact mul_pos (base_pos ht) (by positivity)

theorem base_half {t : ℝ} (ht : 0 < t) : baseFactor (t/2) ≤ 4*baseFactor t := by
  have h : √(π*(2*t)) ≤ 2*√(π*t) := by
    rw [sqrt_le_iff]
    exact ⟨by positivity,by rw [mul_pow,sq_sqrt (by positivity)]; nlinarith [mul_pos pi_pos ht]⟩
  unfold baseFactor
  rw [mul_div_cancel₀ t (by norm_num : (2:ℝ) ≠ 0)]
  have hl : (√(π*t))⁻¹ ≤ 2*(√(π*(2*t)))⁻¹ := by
    rw [← one_div,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity),one_mul]; exact h
  exact (mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ 1/(π*t))).trans
    (le_of_eq (by ring))

theorem half_upper (hB : BridgeLaw B) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (a : ℝ) (z : Pose) :
    profile B (t/2) a z ≤ ceiling t := by
  have := peak_pos
  exact (upper_envelope B hB (half_pos ht) (by linarith) a z).trans
    ((mul_le_mul_of_nonneg_right (base_half ht) (by positivity)).trans
      (le_of_eq (by unfold ceiling; ring)))

theorem positive_profile (hB : BridgeLaw B) {t : ℝ} (ht : 0 < t) (a : ℝ) (z : Pose) :
    0 < profile B t a z :=
  lt_of_lt_of_le (div_pos (bottom_pos ht z) (by norm_num)) (lower_envelope B hB ht a z)

theorem ratio (hB : BridgeLaw B) {t : ℝ} (ht : 0 < t) (a : ℝ) (z : Pose) :
    t * (log (ceiling t) - log (profile B t a z)) ≤ entropyCost * size z := by
  have h₁ := base_pos ht
  have h₂ := peak_pos
  have hb : 0 < bottom t z/1024 := div_pos (bottom_pos ht z) (by norm_num)
  have hl := Real.log_le_log hb (lower_envelope B hB ht a z)
  refine (mul_le_mul_of_nonneg_left (sub_le_sub_left hl _) ht.le).trans ?_
  have e : ceiling t / (bottom t z / 1024) =
      (8192*peakFactor/t) * exp (exponent z / (2*t)) := by
    unfold ceiling bottom
    rw [neg_div,exp_neg]
    field_simp
    ring
  rw [← Real.log_div (ceiling_pos ht).ne' hb.ne', e, Real.log_mul (by positivity) (by positivity), log_exp]
  have he := Real.log_le_sub_one_of_pos (by positivity : 0 < 8192*peakFactor/t)
  have h := mul_le_mul_of_nonneg_left he ht.le
  rw [mul_sub,mul_div_cancel₀ _ ht.ne',mul_one] at h
  have e' : t*(exponent z/(2*t)) = exponent z/2 := by field_simp; ring
  rw [mul_add,e']
  have hz : 0 ≤ z.1^2 + z.2.1^2 := by positivity
  unfold exponent entropyCost size
  linarith only [ht,h,mul_nonneg h₂.le hz,mul_nonneg (sq_nonneg (2*π)) hz,hz,sq_nonneg (2*π),zero_le_one (α := ℝ)]

theorem wiener_ratio (A : Wiener μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t, 0 < t → t ≤ 1 → ∃ M : ℝ, 0 < M ∧
      ∀ a z, profile (pinned A) (t/2) a z ≤ M ∧ 0 < profile (pinned A) t a z ∧
        t * (log M - log (profile (pinned A) t a z)) ≤ C * size z := by
  have := peak_pos
  exact ⟨entropyCost,by unfold entropyCost; positivity,fun t ht hu =>
    ⟨ceiling t,ceiling_pos ht,fun a z =>
      ⟨half_upper _ (pinned_law A) ht hu a z,positive_profile _ (pinned_law A) ht a z,
        ratio _ (pinned_law A) ht a z⟩⟩⟩

end Regularity

end Sew

end Lift
end Vision
end BridgeSpectrum

