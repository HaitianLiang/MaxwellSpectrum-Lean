import BoxAverage

/-! Unweighted horizontal Poincaré inequality on arbitrarily small boxes with an enlarged energy domain. -/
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

theorem box_pos (z : Pose) {r : ℝ} (hr : 0 < r) : 0 < volume.real (closedBall z r) :=
  ENNReal.toReal_pos (measure_closedBall_pos volume z hr).ne'
    (isCompact_closedBall z r).measure_lt_top.ne

theorem interior_raw (z : Pose) {R L r : ℝ} (hL : 0 < L) (hu : L ≤ 1)
    (hR : r+4*L ≤ R) (hr : 0 < r) (hw : 2*r ≤ L*sin (L/2)/4) (f : smooth) :
    let B := closedBall z r
    let W := closedBall (0:Pose) (2*r)
    volume.real B * (∫ x in B, (f.val x-boxMean B f)^2) ≤
      volume.real W * (30 * ∫ y in closedBall z R, flat f y) := by
  intro B W
  let F := fun x w => (f.val (x+w)-f.val x)^2
  have hB : IsCompact B := isCompact_closedBall _ _
  have hW : IsCompact W := isCompact_closedBall _ _
  have hf := (test_C1 f).continuous
  have hc : Continuous (Function.uncurry F) :=
    ((hf.comp (continuous_fst.add continuous_snd)).sub (hf.comp continuous_fst)).pow 2
  have hi : Integrable (Function.uncurry F) ((volume.restrict B).prod (volume.restrict W)) := by
    rw [Measure.prod_restrict]
    exact hc.continuousOn.integrableOn_compact (hB.prod hW)
  have hm : (∫ x in B, volume.real B * (f.val x-boxMean B f)^2) ≤
      ∫ x in B, ∫ w in W, F x w := by
    refine setIntegral_mono_on
      ((continuous_const.mul ((hf.sub continuous_const).pow 2)).continuousOn.integrableOn_compact hB)
      hi.integral_prod_left hB.measurableSet ?_
    intro x hx
    exact (mean_error B hB (box_pos z hr) f (f.val x)).trans
      (box_displacements hx ((hf.sub continuous_const).pow 2) (fun _ => sq_nonneg _))
  rw [integral_const_mul,integral_integral_swap hi] at hm
  apply hm.trans
  have he : (∫ w in W, ∫ x in B, F x w) ≤
      ∫ _w in W, (30 * ∫ y in closedBall z R, flat f y) := by
    refine setIntegral_mono_on hi.integral_prod_right (integrableOn_const.mpr
      (Or.inr hW.measure_lt_top)) hW.measurableSet ?_
    intro w h
    have h' : ‖w‖ ≤ 2*r := by simpa only [mem_closedBall,dist_zero_right] using
      (show w ∈ closedBall 0 (2*r) from h)
    exact translation_energy z hL hu hR w (h'.trans hw) f
  simpa only [setIntegral_const,smul_eq_mul] using he

theorem interior_poincare (z : Pose) {R : ℝ} (hR : 0 < R) :
    ∃ r C : ℝ, 0 < r ∧ r < R ∧ 0 < C ∧
      ∀ f : smooth, (∫ x in closedBall z r, (f.val x-boxMean (closedBall z r) f)^2) ≤
        C * ∫ y in closedBall z R, flat f y := by
  let L := min 1 (R/6)
  have hL : 0 < L := lt_min one_pos (by positivity)
  have hu : L ≤ 1 := min_le_left _ _
  have hl : L ≤ R/6 := min_le_right _ _
  have h : 0 < sin (L/2) := sin_pos_of_pos_of_lt_pi (half_pos hL) (by linarith [pi_gt_three])
  let r := L*sin (L/2)/8
  have hr : 0 < r := by unfold r; positivity
  have hu' : r ≤ L/8 := by
    unfold r
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hL.le (sin_le_one _)) (by norm_num)
  have hw : 2*r ≤ L*sin (L/2)/4 := by unfold r; linarith
  let M := volume.real (closedBall z r)
  let N := volume.real (closedBall (0:Pose) (2*r))
  have hp : 0 < M := box_pos z hr
  have hn : 0 < N := box_pos _ (by positivity)
  refine ⟨r,N*30/M,hr,by linarith,by positivity,?_⟩
  intro f
  apply le_of_mul_le_mul_left _ hp
  rw [← mul_assoc M,mul_div_cancel₀ _ hp.ne',mul_assoc N]
  exact interior_raw z hL hu (by linarith) hr hw f

end Trial
end Lift
end Vision
end BridgeSpectrum
