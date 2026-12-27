import FrozenPlane

/-! Tonelli at the critical scale. The normalized first variance is one for almost every short path. -/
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

open Pair.Rotating
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (B : PinnedGaussian μ) (i : Bool)

theorem origin_first (β : ℝ → ℝ) : (adaptedM i originArgs β).a = 1 := by
  simp [adaptedM,originArgs,compactArg,shortGram,gram,compX,unitTime,setIntegral_const,
    Real.volume_real_Icc]

theorem origin_meas {X : Type*} [MeasurableSpace X] {ω : X → Ω} (ho : Measurable ω) :
    MeasSym (fun x => adaptedM i originArgs (B.path (ω x))) := by
  let Y (x : X) (s : ℝ) := compY i 0 (incline i originArgs (B.path (ω x))) s
  have hy : Measurable (Function.uncurry Y) := by
    have hp : Measurable (fun z : X × ℝ => B.path (ω z.1) z.2) :=
      B.joint.comp ((ho.comp measurable_fst).prodMk measurable_snd)
    simp only [Function.uncurry,Y,compY,incline,originArgs,compactArg,zero_mul,sinc_zero,
      one_mul,neg_zero,zero_add,sub_zero]
    exact measurable_const.mul (measurable_const.mul hp)
  refine ⟨?_,?_,?_⟩
  · simp_rw [origin_first]; exact measurable_const
  · have hh : Measurable (fun x => ∫ u in unitTime, Y x u) :=
      hy.stronglyMeasurable.integral_prod_right'.measurable
    simpa only [adaptedM,originArgs,compactArg,shortGram,gram,compX,zero_mul,cos_zero,
      mul_one,Y] using hh
  · exact (hy.pow_const 2).stronglyMeasurable.integral_prod_right'.measurable

theorem frozen_meas : Measurable (Function.uncurry fun y z =>
    ENNReal.ofReal (frozen B i y z)) := by
  have hm := (origin_meas B i (X := Point × Ω × Ω) measurable_snd.snd).spatialM 1 measurable_fst
  have hp (x : ℝ) : 0 ≤ 2*ridge x := by unfold ridge; positivity
  simp only [Function.uncurry,frozen,ENNReal.ofReal_mul (hp _),shortShape,
    show originArgs.2.2.1 = 1 from rfl,one_mul,bell_spatial]
  exact Measurable.mul (by unfold ridge; fun_prop) hm

variable [IsProbabilityMeasure μ]

theorem frozen_mass : (∫⁻ y, profileMass B i y) = ENNReal.ofReal prK := by
  refine (lintegral_lintegral_swap (f := fun y z => ENNReal.ofReal (frozen B i y z))
    (μ := volume) (ν := μ.prod μ) (frozen_meas B i).aemeasurable).trans ?_
  calc
    _ = ∫⁻ _z, ENNReal.ofReal prK ∂μ.prod μ := by
      apply lintegral_congr_ae
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae (half_avoid B 0)] with z hz
      have hg : good (adaptedM i originArgs (B.path z.2)) :=
        adapted_pos B i (D := 0) (u := 0) (w := 1) (by norm_num)
          (by rw [zero_mul,abs_zero]; positivity) (by norm_num) _ hz
      simp only [frozen,shortShape,show originArgs.2.2.1 = 1 from rfl,one_mul]
      exact ridge_integral hg (origin_first i _)
    _ = _ := by simp

end Trial
end Lift
end Vision
end BridgeSpectrum
