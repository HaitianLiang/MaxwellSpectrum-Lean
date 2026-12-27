import RawDensity
import WienerPin

/-! Unfolding an arbitrary nonnegative periodic test and sampling the Gaussian terminal angle. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
open Pair.Rotating

namespace Sew
open scoped ENNReal

open ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  (B : PinnedGaussian μ) [IsProbabilityMeasure μ]

theorem std_integral {t : ℝ} (ht : 0 < t) (a : ℝ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ x, kernel1 (2*t) (x-a) * g x) = ∫⁻ z, g (a+√t*z) ∂stdLaw := by
  have hf : Measurable (fun z => a+√t*z) := by fun_prop
  let v : ℝ≥0 := ⟨t,ht.le⟩
  have hv : v ≠ 0 := by
    intro h
    exact ht.ne' (congrArg (fun r : ℝ≥0 => (r:ℝ)) h)
  have he : stdLaw.map (fun z => a+√t*z) = gaussianReal a v := by
    have e : (fun z => a+√t*z) = (fun y : ℝ => a+y) ∘ (fun z => √t*z) := rfl
    rw [e,← Measure.map_map (by fun_prop) (by fun_prop),stdLaw,gaussianReal_map_const_mul,
      gaussianReal_map_const_add,mul_zero,zero_add,mul_one]
    congr 1
    ext
    exact sq_sqrt ht.le
  rw [← lintegral_map hg hf,he,gaussianReal_of_var_ne_zero _ hv,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hg]
  apply lintegral_congr
  intro x
  simp only [Pi.mul_apply,kernel1,gaussianPDF,gaussianPDFReal]
  change _ = ENNReal.ofReal ((√(2*π*t))⁻¹*exp (-(x-a)^2/(2*t))) * g x
  rw [show π*(2*t) = 2*π*t by ring]

def tested (T a : ℝ) (f : Pose → ℝ≥0∞) (x : ℝ) :=
  ∫⁻ q : Point, single B T a (x-a) q * f (pose q x)

theorem tested_meas (T a : ℝ) {f : Pose → ℝ≥0∞} (hf : Measurable f) :
    Measurable (tested B T a f) := by
  have hm : Measurable (fun z : ℝ × Point => single B T a (z.1-a) z.2 * f (pose z.2 z.1)) :=
    (single_measurable B T a (measurable_fst.sub_const _) measurable_snd).mul
      (hf.comp (show Measurable (fun z : ℝ × Point => pose z.2 z.1) by unfold pose; fun_prop))
  exact hm.lintegral_prod_right'

theorem unwrap (T a : ℝ) {f : Pose → ℝ≥0∞} (hf : Measurable f)
    (hp : ∀ z, f (translate z) = f z) :
    (∫⁻ z, transition B (T/2) (target a) z * f z ∂base) =
      ∫⁻ x, tested B T a f x := by
  rw [change_chart ((transition_meas B _ _).mul hf),← unfold_period]
  have hm (n : ℤ) : Measurable (fun x => tested B T a f (x+n*π)) :=
    (tested_meas B T a hf).comp (by fun_prop)
  rw [← lintegral_tsum (fun n => (hm n).aemeasurable)]
  apply lintegral_congr
  intro x
  have h (n : ℤ) : Measurable (fun q : Point =>
      single B T a (winding (x-a) n) q * f (pose q x)) :=
    (single_measurable B T a measurable_const measurable_id).mul
      (hf.comp (show Measurable (fun q : Point => pose q x) by unfold pose; fun_prop))
  simp_rw [series_chart,series,← ENNReal.tsum_mul_right]
  rw [lintegral_tsum (fun n => (h n).aemeasurable)]
  apply tsum_congr
  intro n
  apply lintegral_congr
  intro q
  have hper : Function.Periodic (fun y => f (pose q y)) π := fun y => hp (pose q y)
  have hq : f (pose q (x+n*π)) = f (pose q x) := by
    simpa only [zsmul_eq_mul] using hper.zsmul n x
  rw [winding,show x-a+n*π=x+n*π-a by ring,hq]

end Sew

end Lift
end Vision
end BridgeSpectrum

