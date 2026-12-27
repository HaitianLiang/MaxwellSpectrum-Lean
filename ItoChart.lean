import ItoCore
import Mathlib.MeasureTheory.Function.Floor

/-! A jointly measurable one-step map driven by two independent Wiener samples, reduced modulo π. -/
noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal
namespace BridgeSpectrum
namespace Vision
namespace Lift
namespace Sew
namespace SpatialIto

open Pair.Rotating Regularity

def chartRep (y : Pose) : Pose := (y.1,y.2.1,y.2.2 - ⌊y.2.2/π⌋*π)

theorem chart_meas : Measurable chartRep := by
  have h : Measurable (fun y : Pose => y.2.2) := measurable_snd.comp measurable_snd
  have m : Measurable (fun n : ℤ => (n:ℝ)) := measurable_of_countable _
  exact measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
    (h.sub ((m.comp (h.div_const π).floor).mul measurable_const)))

theorem chart_period (y : Pose) : chartRep (translate y) = chartRep y := by
  have he : (y.2.2 + π) / π = y.2.2/π + 1 := by
    rw [add_div,div_self pi_pos.ne']
  simp only [chartRep,translate,he,Int.floor_add_one,Int.cast_add,Int.cast_one]
  congr 2
  ring

theorem chart_fix (y : Pose) (hy : y ∈ fundamental) : chartRep y = y := by
  have h : ⌊y.2.2/π⌋ = 0 := Int.floor_eq_zero_iff.mpr
    ⟨div_nonneg hy.1 pi_pos.le,(div_lt_one pi_pos).mpr hy.2⟩
  simp [chartRep,h]

theorem chart_mem (y : Pose) : chartRep y ∈ fundamental := by
  have hu := (le_div_iff₀ pi_pos).mp (Int.floor_le (y.2.2/π))
  have hl := (div_lt_iff₀ pi_pos).mp (Int.lt_floor_add_one (y.2.2/π))
  change _ ∈ Ico (0:ℝ) π
  simp only [chartRep,mem_Ico]
  constructor <;> linarith

def motion (z y : Pose) : Pose :=
  shiftXY z (pose (spin z.2.2 (y.1,y.2.1)) (z.2.2+y.2.2))

theorem motion_meas : Measurable (Function.uncurry motion) := by
  unfold Function.uncurry motion shiftXY pose spin
  fun_prop

theorem motion_period (z y : Pose) : motion z (translate y) = translate (motion z y) := by
  simp [motion,translate,shiftXY,pose,add_assoc]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (A : Wiener μ)

theorem motion_draw (t : ℝ) (z : Pose) (w : Ω × Point) :
    motion z (draw A t origin w) = draw A t z w := by
  ext <;> simp [motion,pose,spin,shiftXY,draw,origin,speed] <;> ring

variable [IsProbabilityMeasure μ]

def evolve (t : ℝ) (z : Pose) (w : Ω × Ω) : Pose :=
  chartRep (motion z (endpoint A t origin w))

theorem evolve_joint (t : ℝ) : Measurable (Function.uncurry (evolve A t)) :=
  by
    have h : Measurable (fun w : Pose × (Ω × Ω) => (w.1,endpoint A t origin w.2)) :=
      measurable_fst.prodMk ((endpoint_meas A t origin).comp measurable_snd)
    simpa only [Function.comp_def,Function.uncurry,evolve] using
      chart_meas.comp (motion_meas.comp h)

theorem evolve_meas (t : ℝ) (z : Pose) : Measurable (evolve A t z) :=
  by
    simpa only [Function.comp_def,Function.uncurry,id_eq] using
      (evolve_joint A t).comp ((measurable_const (a := z)).prodMk measurable_id)

theorem evolve_test {t : ℝ} (ht : 0 < t) (z : Pose) {f : Pose → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ w, f (evolve A t z w) ∂μ.prod μ) =
      ∫⁻ y, transition (pinned A) t z y * f y ∂base := by
  let g := f ∘ chartRep
  let G := fun y => g (motion z y)
  have hg : Measurable g := hf.comp chart_meas
  have hp : ∀ y, g (translate y) = g y := by simp [g,chart_period]
  have hG : Measurable G := by
    simpa only [G,Function.comp_def,Function.uncurry,id_eq] using
      hg.comp (motion_meas.comp ((measurable_const (a := z)).prodMk measurable_id))
  have hP : ∀ y, G (translate y) = G y := by simp [G,motion_period,hp]
  change (∫⁻ w, G (endpoint A t origin w) ∂μ.prod μ) = _
  rw [← transition_ito A ht _ hG hP,sample_lintegral A ht _ hG hP]
  simp only [G,motion_draw]
  rw [← sample_lintegral A ht _ hg hp]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) fundamental_measurable] with y hy
  simp only [g,Function.comp_apply,chart_fix y hy]

def marginal (t : ℝ) (z : Pose) : Measure Pose := (μ.prod μ).map (evolve A t z)

theorem marginal_eq {t : ℝ} (ht : 0 < t) (z : Pose) :
    marginal A t z = base.withDensity (transition (pinned A) t z) := by
  ext S hS
  have hm : Measurable (S.indicator (fun _ => (1:ℝ≥0∞))) := measurable_const.indicator hS
  have he := evolve_test A ht z hm
  erw [← lintegral_map hm (evolve_meas A t z),
    ← lintegral_withDensity_eq_lintegral_mul _ (transition_meas _ _ _) hm] at he
  simpa [marginal,lintegral_indicator hS] using he

end SpatialIto
end Sew
end Lift
end Vision
end BridgeSpectrum
