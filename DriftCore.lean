import DriftCeiling
import DriftFlat

/-! Comparison of the actual law with a product on every spatial ball, and the resulting core estimate for arbitrary smooth tests. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


open Metric

def driftRegion (n : ℕ) (r : ℝ) := {z : Full n | z.2 ∈ ball 0 r}
theorem driftRegion_meas (n : ℕ) (r : ℝ) : MeasurableSet (driftRegion n r) :=
  measurable_snd measurableSet_ball

def driftInside (hn : 3 ≤ n) (T r : ℝ) (g : Full n → ℝ≥0∞) :=
  ∫⁻ z, (driftRegion n r).indicator g z.val ∂maxwellMeasure hn T

set_option maxHeartbeats 500000 in
theorem drift_upper (hn : 3 ≤ n) {T : ℝ} (ht : 0 < T) (hv : speed n (T/2) ≤ 1)
    (r : ℝ) {g : Full n → ℝ≥0∞} (hg : Measurable g) :
    ENNReal.ofReal (T/2)^(3*n) * driftInside hn T r g ≤
      driftPeak n * windObservable hn T (windPatch r g) := by
  let t := T/2
  let i := originIndex hn
  let b := ray i
  let G := (driftRegion n r).indicator g
  have hG : Measurable G := hg.indicator (driftRegion_meas n r)
  let P (y : Coord n) (q : Space n) := posteriorWeight hn t b y q * G (quotientPoint (y,q))
  have hp : Measurable (Function.uncurry P) :=
    ((profile_meas hn t 0 measurable_fst measurable_snd).mul
      (joint_apply (density_joint hn _) measurable_id measurable_const)).mul
        (hG.comp ((project_meas.comp measurable_fst).prodMk measurable_snd))
  let D := windMass hn T
  let A := ENNReal.ofReal t ^ (3*n)
  have h : D * (A * driftInside hn T r g) ≤
      D * (driftPeak n * windObservable hn T (windPatch r g)) := by
    rw [mul_left_comm,mul_left_comm D (driftPeak _)]
    unfold D
    rw [windObservable,maxwellMeasure,windMass,
      angular_formula hn ht _ (windPatch_meas _ hg),massFactor,mul_assoc,driftInside,
      spatial_bayes hn ht i hG]
    have hm : Measurable (fun y => angularSum hn t b y * windPatch r g (project y)) :=
      (angular_meas hn t b).mul ((windPatch_meas _ hg).comp project_meas)
    have hh : Measurable (fun y => ∫⁻ q, P y q) := hp.lintegral_prod_right'
    change A * (wrapped t b * ∫⁻ y, ∫⁻ q, P y q ∂volume ∂angleLaw n t) ≤ _
    rw [← mul_assoc,← lintegral_const_mul _ hh,← lintegral_const_mul _ hm]
    refine lintegral_mono fun y => ?_
    have hq : Measurable (P y) := joint_apply (F := P) hp (measurable_const (a := y)) (measurable_id (α := Space n))
    have ha : Measurable (fun q => G (quotientPoint (y,q))) :=
      hG.comp ((measurable_const (a := project y)).prodMk (measurable_id (α := Space n)))
    have he : windPatch r g (project y) = ∫⁻ q, G (quotientPoint (y,q)) := by
      rw [windPatch,← lintegral_indicator measurableSet_ball]
      refine lintegral_congr fun q => ?_
      by_cases hq : q ∈ ball (0:Space n) r
      · exact (Set.indicator_of_mem hq _).trans (Set.indicator_of_mem
          (show quotientPoint (y,q) ∈ driftRegion n r from hq) _).symm
      exact (Set.indicator_of_not_mem hq _).trans (Set.indicator_of_not_mem
        (show quotientPoint (y,q) ∉ driftRegion n r from hq) _).symm
    rw [he,← mul_assoc (driftPeak n),← lintegral_const_mul _ hq,← lintegral_const_mul _ ha]
    refine lintegral_mono fun q => ?_
    unfold P
    rw [← mul_assoc,mul_assoc A]
    exact mul_le_mul_right' (drift_point hn (half_pos ht) hv _ _ _) _
  have hu : D⁻¹ * D = 1 := wind_cancel hn ht
  simpa only [← mul_assoc,hu,one_mul] using mul_le_mul_left' h D⁻¹

def driftCoreConst (n : ℕ) := driftPeak n * driftFlatConst n

theorem driftCore_finite (hn : 3 ≤ n) : driftCoreConst n < ⊤ :=
  ENNReal.mul_lt_top (driftPeak_finite hn) (ENNReal.mul_lt_top (driftConst_finite hn) measure_ball_lt_top)

theorem drift_core (hn : 3 ≤ n) {T c : ℝ} (ht : 0 < T) (hu : T/2 ≤ 1)
    (hv : speed n (T/2) ≤ 1) {b : Coord n} (hc : driftControl b c)
    {f : Full n → ℝ} (hf : testClass f) :
    ENNReal.ofReal (T/2)^(3*n) *
      driftInside hn T (c*(T/2)) (driftLocal f (c*(T/2))) ≤
      driftCoreConst n * (driftToll (T/2) * ENNReal.ofReal (physicalEnergy hn T f)) := by
  rw [driftCoreConst,mul_assoc]
  exact (drift_upper hn ht hv _ (driftLocal_meas hn hf _)).trans
    (mul_le_mul_left' (drift_flat hn ht hu hv hc hf) _)

end Roots
end MaxwellNetwork
