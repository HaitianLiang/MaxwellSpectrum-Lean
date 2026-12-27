import LegGeometry

/-! Addition of independent centered Gaussians and the midpoint fluctuation of the two half paths. -/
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

theorem sum_normal {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {m : Measure X} {n : Measure Y} [IsProbabilityMeasure m] [IsProbabilityMeasure n]
    {f : X → ℝ} {g : Y → ℝ} {v w : ℝ≥0} (hf : Measurable f) (hg : Measurable g)
    (h₁ : m.map f = gaussianReal 0 v) (h₂ : n.map g = gaussianReal 0 w) :
    (m.prod n).map (fun z => f z.1 + g z.2) = gaussianReal 0 (v+w) := by
  apply Measure.ext_of_charFun
  funext t
  have hp : Measurable (fun z : X × Y => f z.1 + g z.2) := by fun_prop
  let e := fun x : ℝ => Complex.exp (t*x*Complex.I)
  have he : Continuous e := by unfold e; fun_prop
  have ha (x y : ℝ) : e (x+y) = e x * e y := by
    simp only [e,Complex.ofReal_add,mul_add,add_mul,Complex.exp_add]
  have hb : charFun ((m.prod n).map (fun z => f z.1 + g z.2)) t =
      charFun (m.map f) t * charFun (n.map g) t := by
    simp only [charFun_apply_real]
    change (∫ z, e z ∂(m.prod n).map _) = (∫ z, e z ∂m.map f) * ∫ z, e z ∂n.map g
    rw [integral_map hp.aemeasurable he.aestronglyMeasurable,
      integral_map hf.aemeasurable he.aestronglyMeasurable,
      integral_map hg.aemeasurable he.aestronglyMeasurable,
      ← integral_prod_mul (fun x => e (f x)) (fun y => e (g y))]
    exact integral_congr_ae (Eventually.of_forall fun _ => ha _ _)
  rw [hb,h₁,h₂,charFun_gaussianReal,charFun_gaussianReal,charFun_gaussianReal,← Complex.exp_add]
  congr 1
  push_cast
  ring

def midLaw := gaussianReal 0 (1/4)
instance midProbability : IsProbabilityMeasure midLaw := by unfold midLaw; infer_instance
def space {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) := midLaw.prod (μ.prod μ)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
instance spaceProbability : IsProbabilityMeasure (space μ) := by unfold space; infer_instance

def half (v : ℝ) (β : ℝ → ℝ) (r : ℝ) := r*v + √(1/2)*β r

theorem half_normal {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
    {P : Y → ℝ → ℝ} {r : ℝ} (hr : r ∈ unitTime)
    (hp : Measurable (fun y => P y r))
    (hg : ν.map (fun y => P y r) = gaussianReal 0 ⟨r*(1-r),mul_nonneg hr.1 (sub_nonneg.mpr hr.2)⟩)
    (s : ℝ) (hs : s = r/2 ∨ s = 1-r/2) (hv : 0 ≤ s*(1-s)) :
    (midLaw.prod ν).map (fun z => half z.1 (P z.2) r) = gaussianReal 0 ⟨s*(1-s),hv⟩ := by
  have h₁ := gaussianReal_map_const_mul (μ := 0) (v := 1/4) r
  rw [mul_zero] at h₁
  have h₂ := gaussianReal_map_const_mul (μ := 0)
    (v := ⟨r*(1-r),mul_nonneg hr.1 (sub_nonneg.mpr hr.2)⟩) (√(1/2))
  rw [mul_zero,← hg,Measure.map_map (show Measurable (fun y : ℝ => √(1/2)*y) by fun_prop) hp] at h₂
  refine (sum_normal (m := midLaw) (f := fun v => r*v) (g := fun z => √(1/2)*P z r)
    (by fun_prop) (measurable_const.mul hp) h₁ h₂).trans ?_
  congr 1
  ext
  simp only [NNReal.coe_add,NNReal.coe_mul,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)]
  change r^2 * (1/4) + (1/2) * (r*(1-r)) = s*(1-s)
  rcases hs with rfl|rfl <;> ring

end Sew

end Lift
end Vision
end BridgeSpectrum

