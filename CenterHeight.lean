import CenterKernel

/-! The angular action on the spatial origin controls the exact density up to a time polynomial. -/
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
    (A : Wiener μ)

abbrev visionKernel := explicitKernel (pinned A) (twice_wiener A)

def centerScale (p : Parameters (visionKernel A)) :=
  ((visionKernel A).normalizer p.T origin (target p.angle)).toReal⁻¹ * (pref p.T)^2

theorem centerScale_pos (p : Parameters (visionKernel A)) : 0 < centerScale A p := by
  have h := ENNReal.toReal_pos ((visionKernel A).norm_pos p.time origin (target p.angle))
    ((visionKernel A).norm_finite p.time origin (target p.angle))
  have ht := p.time
  unfold centerScale pref
  positivity

def bill (a d t : ℝ) := (t-a)^2+(t-d)^2

theorem center_pair (p : Parameters (visionKernel A)) {a : ℝ} (ha : a = 0 ∨ a = π) (t : ℝ) :
    p.density (target t) =
      ((visionKernel A).normalizer p.T origin (target p.angle)).toReal⁻¹ *
      ((series (pinned A) p.T 0 (t-a) (0,0)).toReal *
       (series (pinned A) p.T p.angle t (0,0)).toReal) := by
  have h : series (pinned A) p.T 0 (t-a) (0,0) = series (pinned A) p.T 0 t (0,0) := by
    rcases ha with h|h
    · rw [h,sub_zero]
    · rw [h,← series_period (pinned A) p.T 0 (t-π),sub_add_cancel]
  rw [h]
  change _ * ((transition (pinned A) (p.T/2) (target 0) (pose (0,0) t)).toReal *
      (transition (pinned A) (p.T/2) (target p.angle) (pose (0,0) t)).toReal) = _
  rw [series_chart,series_chart]

theorem center_min (p : Parameters (visionKernel A)) {a : ℝ} (ha : a = 0 ∨ a = π) (t : ℝ) :
    centerScale A p * exp (-bill a p.angle t / p.T) ≤ p.density (target t) := by
  have h₁ := center_lower (pinned A) (twice_wiener A) p.time 0 (t-a)
  rw [sub_zero] at h₁
  have h₂ := center_lower (pinned A) (twice_wiener A) p.time p.angle t
  rw [center_pair A p ha]
  have hp : 0 < pref p.T := by have := p.time; unfold pref; positivity
  have hn := ENNReal.toReal_nonneg (a := ((visionKernel A).normalizer p.T origin (target p.angle)))
  have hm := mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ (by positivity) ENNReal.toReal_nonneg)
    (inv_nonneg.mpr hn)
  refine le_trans (le_of_eq ?_) hm
  rw [centerScale,bill,neg_add,add_div,exp_add]
  ring

theorem center_max (p : Parameters (visionKernel A)) {R a t : ℝ}
    (ht : p.T ≤ 1) (hr : |p.tilt| ≤ R) (ha : a = 0 ∨ a = π)
    (hu : |t-a| ≤ π/2) (hv : |t-π/2| ≤ π/2) :
    p.density (target t) ≤
      centerScale A p * exp (-bill a p.angle t/p.T) * (coarseFee R/p.T)^2 := by
  have hR := (abs_nonneg _).trans hr
  have h₁ := center_upper (pinned A) (pinned_law A) p.time ht
    (by simpa using hR : |(0:ℝ)| ≤ R) hu 0 (t-a) (by ring)
  rw [sub_zero] at h₁
  have h₂ := center_upper (pinned A) (pinned_law A) p.time ht hr hv p.angle t
    (by unfold Parameters.angle; ring)
  rw [center_pair A p ha]
  have hp : 0 < pref p.T := by have := p.time; unfold pref; positivity
  have hpp := p.time
  have hf := coarseFee_pos R
  have hn := ENNReal.toReal_nonneg (a := ((visionKernel A).normalizer p.T origin (target p.angle)))
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul h₁ h₂ ENNReal.toReal_nonneg (by positivity)) (inv_nonneg.mpr hn)) (le_of_eq ?_)
  rw [centerScale,bill,neg_add,add_div,exp_add]
  ring

end Trial
end Lift
end Vision
end BridgeSpectrum
