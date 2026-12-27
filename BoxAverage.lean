import MoveDisplacement

/-! Unweighted local means and reduction of squared oscillation to an integral over displacements. -/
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

open Metric

def boxMean (B : Set Pose) (f : smooth) := (∫ y in B, f.val y)/volume.real B

theorem mean_error (B : Set Pose) (hB : IsCompact B) (hp : 0 < volume.real B)
    (f : smooth) (u : ℝ) :
    volume.real B * (u-boxMean B f)^2 ≤ ∫ y in B, (f.val y-u)^2 := by
  let m := boxMean B f
  let a := m-u
  have he : (∫ y in B, f.val y) = volume.real B * m := (mul_div_cancel₀ _ hp.ne').symm
  have hc := (test_C1 f).continuous
  have hi := (hc.sub (continuous_const (y := u))).continuousOn.integrableOn_compact
    (μ := volume) hB
  have hj := hc.continuousOn.integrableOn_compact (μ := volume) hB
  have hs : (∫ y in B, (2*a)*(f.val y-u)) ≤ ∫ y in B, (f.val y-u)^2+a^2 := by
    refine setIntegral_mono_on (hi.const_mul _) ((((hc.sub continuous_const).pow 2).add
      continuous_const).continuousOn.integrableOn_compact hB) hB.measurableSet ?_
    intro y _
    linarith only [sq_nonneg (f.val y-u-a)]
  have hint (c : ℝ) : IntegrableOn (fun _ => c) B (volume : Measure Pose) :=
    integrableOn_const.mpr (Or.inr hB.measure_lt_top)
  rw [integral_const_mul,integral_sub hj (hint _),he,setIntegral_const,smul_eq_mul,
    integral_add (((hc.sub continuous_const).pow 2).continuousOn.integrableOn_compact hB)
      (hint _),setIntegral_const,smul_eq_mul] at hs
  change volume.real B * (u-m)^2 ≤ _
  unfold a at hs
  linarith only [hs]

theorem box_displacements {z x : Pose} {r : ℝ} (hx : x ∈ closedBall z r)
    {G : Pose → ℝ} (hc : Continuous G) (hn : ∀ y, 0 ≤ G y) :
    (∫ y in closedBall z r, G y) ≤ ∫ w in closedBall (0:Pose) (2*r), G (x+w) := by
  let B := closedBall z r
  let W := closedBall (0:Pose) (2*r)
  have hB : IsCompact B := isCompact_closedBall _ _
  have hW : IsCompact W := isCompact_closedBall _ _
  have ht : MeasurePreserving (fun w => x+w) volume volume := by
    simpa only [add_comm x] using translate_full x
  have hi : Integrable (B.indicator G) :=
    (hc.continuousOn.integrableOn_compact hB).integrable_indicator hB.measurableSet
  have hr := (ht.integrable_comp hi.aestronglyMeasurable).mpr hi
  have hm := integral_map ht.measurable.aemeasurable
    (show AEStronglyMeasurable (B.indicator G) (volume.map (fun w => x+w)) by
      rw [ht.map_eq]; exact hi.aestronglyMeasurable)
  rw [ht.map_eq,integral_indicator hB.measurableSet] at hm
  calc
    _ = ∫ w, B.indicator G (x+w) := hm
    _ = ∫ w in W, B.indicator G (x+w) := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro w hw
      apply indicator_of_not_mem
      intro hy
      apply hw
      rw [mem_closedBall,dist_zero_right]
      have hle := dist_triangle (x+w) z x
      rw [dist_comm z x,dist_eq_norm (x+w) x,add_sub_cancel_left] at hle
      linarith only [hle,mem_closedBall.mp hx,mem_closedBall.mp (show x+w ∈ closedBall z r from hy)]
    _ ≤ _ := by
      refine setIntegral_mono_on hr.integrableOn
        ((hc.comp (continuous_const.add continuous_id)).continuousOn.integrableOn_compact hW)
        hW.measurableSet ?_
      intro w _
      exact indicator_le_self' (fun y _ => hn y) (x+w)

end Trial
end Lift
end Vision
end BridgeSpectrum
