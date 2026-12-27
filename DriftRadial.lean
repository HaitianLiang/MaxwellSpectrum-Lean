import DriftShrink

/-! The only uncontrolled term in the new estimate is one radial difference in the original posterior norm. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


open Metric

def driftRadial (hn : 3 ≤ n) (T : ℝ) (f : Full n → ℝ) :=
  ∫⁻ z, ENNReal.ofReal ((f z.val - f (shrinkPoint (driftScale T) z.val))^2) ∂maxwellMeasure hn T

theorem driftRadial_meas (hn : 3 ≤ n) (T : ℝ) {f : Full n → ℝ} (hf : testClass f) :
    Measurable (fun z : State n =>
      ENNReal.ofReal ((f z.val - f (shrinkPoint (driftScale T) z.val))^2)) := by
  have h : Measurable (shrinkPoint (n := n) (driftScale T)) :=
    measurable_fst.prodMk (measurable_const.smul measurable_snd)
  have hm := full_test_meas hn hf
  exact ((((hm.sub (hm.comp h)).comp measurable_subtype_coe).pow_const (2:ℕ))).ennreal_ofReal

theorem driftLocal_triangle (hn : 3 ≤ n) (T : ℝ) {u : ℝ} (hu : u ≤ 1)
    {f : Full n → ℝ} (hf : testClass f) (z : Full n) :
    driftLocal f u z ≤ 2 * windVolume n *
      ENNReal.ofReal ((f z-f (shrinkPoint (driftScale T) z))^2) +
      2 * driftLocal f u (shrinkPoint (driftScale T) z) := by
  let b := shrinkPoint (driftScale T) z
  have hm : Measurable (fun q => ENNReal.ofReal ((f b-f (z.1,q))^2)) :=
    ((measurable_const.sub
      ((full_test_meas hn hf).comp (measurable_const.prodMk measurable_id))).pow_const (2:ℕ)).ennreal_ofReal
  have h := lintegral_mono (μ := volume.restrict (ball (0:Space n) u))
    (fun q => wind_triangle (f z) (f b) (f (z.1,q)))
  rw [lintegral_add_left measurable_const,lintegral_const_mul _ hm,setLIntegral_const,
    mul_right_comm] at h
  exact h.trans (add_le_add (mul_le_mul_right'
    (mul_le_mul_left' (measure_mono (ball_subset_ball hu)) _) _) le_rfl)

theorem driftVolume_le (n : ℕ) {T : ℝ} (hu : T/2 ≤ 1) : driftVolume n T ≤ 1 :=
  pow_le_one' (ENNReal.ofReal_le_one.mpr hu) _

theorem driftSmall_bound (hn : 3 ≤ n) {T u : ℝ} (ht : 0 < T) (hu : T/2 ≤ 1)
    (hv : speed n (T/2) ≤ 1) (hs : u ≤ T/2) {f : Full n → ℝ} (hf : testClass f) :
    driftSmall hn T u f ≤ windReverseConst n * ENNReal.ofReal (secondMoment hn T f) :=
  (lintegral_mono' (Measure.restrict_mono (ball_subset_ball hs) le_rfl) le_rfl :
    driftSmall hn T u f ≤ windSpatial hn T f).trans
      ((wind_reverse hn ht hu hv (by norm_num : (0:ℝ) < 1/4) le_rfl hf).trans
        (mul_le_mul_left' (ENNReal.ofReal_le_ofReal (sub_le_self _ (sq_nonneg _))) _))

theorem drift_radial_step (hn : 3 ≤ n) {T u : ℝ} (ht : 0 < T) (hu : T/2 ≤ 1/2)
    (hv : speed n (T/2) ≤ 1) (hl : driftScale T ≤ u) (hs : u ≤ T/2)
    {f : Full n → ℝ} (hf : testClass f) :
    driftVolume n T * driftSmall hn T u f ≤ 2 * windVolume n * driftRadial hn T f +
      2 * (driftInside hn T u (driftLocal f u) +
        driftDiscount T * (windReverseConst n * ENNReal.ofReal (secondMoment hn T f))) := by
  let μ := maxwellMeasure hn T
  have ha : T/2 ≤ 1 := by linarith
  have h := lintegral_mono (μ := μ) (fun z => driftLocal_triangle hn T (hs.trans ha) hf z.val)
  have hq : Measurable (shrinkPoint (n := n) (driftScale T)) :=
    measurable_fst.prodMk (measurable_const.smul measurable_snd)
  have hm : Measurable (fun z : State n => driftLocal f u (shrinkPoint (driftScale T) z.val)) :=
    (driftLocal_meas hn hf u).comp (hq.comp measurable_subtype_coe)
  have h' := driftRadial_meas hn T hf
  rw [lintegral_add_left (measurable_const.mul h'),lintegral_const_mul _ h',
    lintegral_const_mul _ hm] at h
  rw [driftSmall_eq hn ht u hf]
  refine (mul_le_mul_left' h _).trans ?_
  rw [mul_add,mul_left_comm (driftVolume n T) 2]
  refine add_le_add (mul_le_of_le_one_left' (driftVolume_le n ha)) (mul_le_mul_left' ?_ _)
  refine (drift_shrink hn ht hu hl (driftLocal_meas hn hf u)).trans
    (add_le_add le_rfl (mul_le_mul_left' ?_ _))
  rw [← driftSmall_eq hn ht u hf]
  exact driftSmall_bound hn ht ha hv hs hf

end Roots
end MaxwellNetwork
