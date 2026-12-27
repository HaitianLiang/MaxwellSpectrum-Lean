import PrecisionLaw
import SingleLaw

/-! Removing the ENNReal infinity convention by Fatou on each spatial slice. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
open Pair.Rotating

namespace Sew
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  (B : PinnedGaussian μ) [IsProbabilityMeasure μ]

/-- This real-valued profile is defined directly by the single-leg series. -/
def profile (t a : ℝ) (z : Pose) :=
  (series B (2*t) a z.2.2 (z.1,z.2.1)).toReal

theorem series_fatou (T a x : ℝ) {q : ℕ → Point} {v : Point} (hq : Tendsto q atTop (𝓝 v)) :
    series B T a x v ≤ liminf (fun n => series B T a x (q n)) atTop := by
  let f := fun (n : ℕ) (z : ℤ × Ω) => ENNReal.ofReal (exp (-coeff B T a x (q n) z))
  have hm (n : ℕ) : Measurable (f n) :=
    (Real.measurable_exp.comp (coeff_meas B T a x (q n)).neg).ennreal_ofReal
  have hl (z : ℤ × Ω) : liminf (fun n => f n z) atTop =
      ENNReal.ofReal (exp (-coeff B T a x v z)) := by
    have hc : Continuous (fun u : Point => exp (-coeff B T a x u z)) := by
      unfold coeff quadratic
      fun_prop
    exact (ENNReal.tendsto_ofReal ((hc.tendsto v).comp hq)).liminf_eq
  have h := lintegral_liminf_le (μ := tiltMeasure B T a x) hm
  simp_rw [hl] at h
  unfold f at h
  simp_rw [tilt_series] at h
  exact h

/-- A continuous real part cannot hide an infinite value. The spatial slice
has finite integral, so finite points are dense. Fatou controls the missing points. -/
theorem series_finite {t : ℝ} (ht : 0 < t) (a : ℝ) (hc : Continuous (profile B t a))
    (x : ℝ) (v : Point) : series B (2*t) a x v ≠ ⊤ := by
  have hm : Measurable (series B (2*t) a x) :=
    series_meas B _ _ measurable_const measurable_id
  have hf : (∫⁻ q : Point, series B (2*t) a x q) ≠ ⊤ := by
    rw [slice B (by positivity)]
    exact angular_finite (by positivity) _
  obtain ⟨q,hq,hl⟩ := mem_closure_iff_seq_limit.mp (Measure.dense_of_ae (ae_lt_top hm hf) v)
  have hg : Continuous (fun w : Point => profile B t a (pose w x)) :=
    hc.comp (show Continuous (fun w : Point => pose w x) by unfold pose; fun_prop)
  have hh : Tendsto (fun n => series B (2*t) a x (q n)) atTop
      (𝓝 (ENNReal.ofReal (profile B t a (pose v x)))) := by
    refine (ENNReal.tendsto_ofReal ((hg.tendsto v).comp hl)).congr' (Eventually.of_forall ?_)
    intro n
    exact ENNReal.ofReal_toReal (ne_of_lt (hq n))
  have h := series_fatou B (2*t) a x hl
  rw [hh.liminf_eq] at h
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h

theorem peak_bound {T : ℝ} (ht : 0 < T) (a x : ℝ) (q : Point) :
    series B T a x q ≤ series B T a x (0,0) := by
  rw [← tilt_series,← tilt_series]
  apply lintegral_mono_ae
  filter_upwards [coeff_bound B ht a (pose q x)] with z hz
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have hn : 0 ≤ coeff B T a x q z := by
    apply le_trans _ hz
    simp only [Radial.size,pose,add_sub_cancel_left]
    positivity
  have he : coeff B T a x (0,0) z = 0 := by simp [coeff,quadratic]
  exact neg_le_neg (he.trans_le hn)

end Sew

end Lift
end Vision
end BridgeSpectrum

