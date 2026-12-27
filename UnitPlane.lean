import PlanePair

/-! Unit total mass of the spatial conditional density, also after averaging the random covariance. -/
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

theorem spatial_unit {M : Sym} (hm : good M) {T : ℝ} (ht : 0 < T) :
    (∫⁻ q : Point, spatial T M q.1 q.2) = 1 := by
  have h : MeasSym (fun _ : Point => M) := ⟨measurable_const,measurable_const,measurable_const⟩
  have ha : 0 < (dual M).a := div_pos hm.2.1 hm.2.2
  have hd := hm.2.2
  have he : (dual M).det = 1/M.det := by
    change M.d/M.det*(M.a/M.det)-(-M.b/M.det)^2 = 1/M.det
    field_simp
    unfold Sym.det
    ring
  have hd' : 0 < (dual M).det := by rw [he]; positivity
  refine (lintegral_prod_symm (fun q : Point => spatial T M q.1 q.2) (μ := volume) (ν := volume)
    (show Measurable (fun q : Point => spatial T M q.1 q.2) from
      h.spatialM T measurable_id).aemeasurable).trans ?_
  simp only [spatial,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [plane_integral ha hd' ht,he,sqrt_div (by norm_num),sqrt_one,
    ← ENNReal.ofReal_mul (by positivity)]
  have hs : 0 < √M.det := sqrt_pos.mpr hd
  rw [show 1/(π*T*√M.det)*(π*T/(1/√M.det)) = 1 by field_simp,ENNReal.ofReal_one]

theorem average_unit {T : ℝ} (ht : 0 < T) (a l : ℝ) :
    (∫⁻ q : Point, averaged B T a l q) = 1 := by
  have hm : Measurable (Function.uncurry (plane B T a l)) :=
    plane_measurable B T a measurable_const measurable_fst measurable_snd
  unfold averaged
  refine (lintegral_lintegral_swap hm.aemeasurable).trans ?_
  calc
    _ = ∫⁻ _ : Ω, (1:ℝ≥0∞) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [matrix_good B (half_pos ht) a l] with ω hω
      exact spatial_unit hω ht
    _ = 1 := by simp

theorem single_unit {T : ℝ} (ht : 0 < T) (a l : ℝ) :
    (∫⁻ q : Point, single B T a l q) = kernel1 T l := by
  unfold single
  rw [lintegral_const_mul' _ _ (show kernel1 T l ≠ ⊤ from ENNReal.ofReal_ne_top),
    average_unit B ht, mul_one]

theorem single_pos {T : ℝ} (ht : 0 < T) (a l : ℝ) (q : Point) :
    0 < single B T a l q := by
  have hk : 0 < kernel1 T l := ENNReal.ofReal_pos.mpr (by positivity)
  refine ENNReal.mul_pos hk.ne' ?_
  intro h
  have hm : Measurable (plane B T a l q) :=
    plane_measurable B T a measurable_const measurable_const measurable_id
  obtain ⟨ω,hω,hg⟩ := ((lintegral_eq_zero_iff hm).mp h |>.and (matrix_good B (half_pos ht) a l)).exists
  have hd := hg.2.2
  have hp : 0 < plane B T a l q ω :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      (ENNReal.ofReal_pos.mpr (exp_pos _)).ne'
  exact hp.ne' hω

end Sew

end Lift
end Vision
end BridgeSpectrum

