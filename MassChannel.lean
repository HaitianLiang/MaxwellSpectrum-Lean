import MassMinor
import MassRoad

/-! Uniform control of translated angular and spatial patch integrals by the true conditional measure. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


open Metric

theorem tilt_minor {T r H : ℝ} (ht : 0 < T) (b p : Coord n) (hp : ∑ i, p i = 0)
    (hc : ∀ x ∈ ball 0 r, lengthSq (x+p) + lengthSq (b-(x+p)) ≤ H)
    {f : Coord n → ℝ≥0∞} (hf : Measurable f) :
    ENNReal.ofReal (exp (-H/T)) *
      (∫⁻ x in ball 0 r, f (x+p) ∂angleLaw n (T/2)) ≤
    ∫⁻ y, radial (T/2) (b-y) * f y ∂angleLaw n (T/2) := by
  let t := T/2
  have hm : Measurable (fun y => radial t (b-y) * f y) :=
    ((radial_meas t).comp (measurable_const.sub measurable_id)).mul hf
  have hu := angle_translate (half_pos ht) hp hm
  refine le_trans ?_ (le_trans hu.le (lintegral_mono fun x => mul_le_of_le_one_left' ?_))
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine le_trans ?_ (setLIntegral_le_lintegral (ball 0 r) _)
    apply setLIntegral_mono' measurableSet_ball
    intro x hx
    rw [← mul_assoc]
    refine mul_le_mul_right' ?_ _
    simp only [radial,t,← ENNReal.ofReal_mul (exp_pos _).le,← Real.exp_add,← add_div,
      ← neg_add,mul_div_cancel₀ T (by norm_num : (2:ℝ) ≠ 0)]
    exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr
      (div_le_div_of_nonneg_right (neg_le_neg (hc x hx)) ht.le))
  exact ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sum_nonneg fun _ _ => sq_nonneg _))
      (by positivity)))

theorem factor_ceiling (hn : 3 ≤ n) {T η a : ℝ} (ht : 0 < T) (hu : speed n (T/2) ≤ 1)
    (he : 0 < η) (he' : η ≤ 1) (hs : T/2 ≤ η) (ha : a = (1-η)*actionMin n) (k : Fin n) :
    ENNReal.ofReal (T/2)^n * massFactor hn T (ray k) ≤
      prefloor n (T/2) * (angularLoss n η * ENNReal.ofReal (exp (-a/T))) := by
  have hh : highCost (ray k) Set.univ (actionMin n) := by
    simpa only [mul_zero,add_zero] using cost_outside k (S := Set.univ) (R := 0)
      (by norm_num) (fun y _ j => sum_nonneg fun _ _ => sq_nonneg _)
  have h := integrated_penalty hn ht hu he he' hs ha MeasurableSet.univ hh
  haveI := maxwell_probability hn ht
  rwa [maxwell_same,angularEvent,Set.preimage_univ,measure_univ,mul_one] at h

def channelFactor (n : ℕ) (T H : ℝ) := ENNReal.ofReal (T/2)^n *
  ((prefloor n (T/2) * cushion n)^2 * ENNReal.ofReal (exp (-H/T)))

def channelCeiling (n : ℕ) (T η a : ℝ) :=
  prefloor n (T/2) * (angularLoss n η * ENNReal.ofReal (exp (-a/T)))

theorem channel_bound (hn : 3 ≤ n) {T η a r H : ℝ} (ht : 0 < T) (hu : speed n (T/2) ≤ 1)
    (he : 0 < η) (he' : η ≤ 1) (hs : T/2 ≤ η) (ha : a = (1-η)*actionMin n)
    (k : Fin n) (p : Coord n) (hp : ∑ i, p i = 0)
    (hc : ∀ x ∈ ball 0 r, lengthSq (x+p) + lengthSq (ray k-(x+p)) ≤ H)
    {g : Full n → ℝ≥0∞} (hg : Measurable g) :
    channelFactor n T H *
      (∫⁻ x in ball 0 r, patchIntegral (T/2) g (x+p) ∂angleLaw n (T/2)) ≤
      channelCeiling n T η a * (∫⁻ z, g z.val ∂maxwellMeasure hn T) := by
  have hv := tilt_minor ht (ray k) p hp hc (patch_meas (T/2) hg)
  have hm := patch_minor hn ht hu k hg
  rw [channelFactor,mul_assoc,mul_assoc]
  refine le_trans (mul_le_mul_left' ((mul_le_mul_left' hv _).trans hm) _) ?_
  rw [← mul_assoc]
  exact mul_le_mul_right' (factor_ceiling hn ht hu he he' hs ha k) _

end Roots
end MaxwellNetwork
