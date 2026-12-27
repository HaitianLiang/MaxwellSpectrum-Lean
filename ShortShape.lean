import ShortStretch

/-! Continuous compactification of the short covariance, including its degenerate angular limit. -/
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

abbrev ShapeArgs := ℝ × ℝ × ℝ × ℝ

def breadth (t v : ℝ) := √t + |t*v|
def shortArgs (t r v : ℝ) : ShapeArgs :=
  (breadth t v,t*v/breadth t v,√t/breadth t v,t*r/breadth t v)
def compactArg (D u w : ℝ) : ShapeArgs := (D,u,w,0)
def incline (i : Bool) (z : ShapeArgs) (β : ℝ → ℝ) (s : ℝ) :=
  -z.2.1*s+z.2.2.1*√(1/2)*β s-z.2.2.2*(if i then 1-s else s)
def adaptedM (i : Bool) (z : ShapeArgs) (β : ℝ → ℝ) :=
  shortGram i z.1 (incline i z β)

theorem breadth_pos {t : ℝ} (ht : 0 < t) (v : ℝ) : 0 < breadth t v :=
  add_pos_of_pos_of_nonneg (sqrt_pos_of_pos ht) (abs_nonneg _)

theorem adapted_cont (i : Bool) {β : ℝ → ℝ} (hb : Continuous β) :
    Continuous (fun z => (adaptedM i z β).a) ∧
    Continuous (fun z => (adaptedM i z β).b) ∧
    Continuous (fun z => (adaptedM i z β).d) := by
  let X := fun z : ShapeArgs => compX z.1 (incline i z β)
  let Y := fun z : ShapeArgs => compY i z.1 (incline i z β)
  have hc : Continuous (Function.uncurry X) := by
    unfold Function.uncurry X compX incline
    cases i <;> simp only [Bool.false_eq_true,if_false,if_true] <;> fun_prop
  have hs : Continuous (Function.uncurry Y) := by
    unfold Function.uncurry Y compY incline
    cases i <;> simp only [Bool.false_eq_true,if_false,if_true] <;> fun_prop
  refine ⟨continuous_parametric_integral_of_continuous
    (f := fun z s => X z s^2) (hc.pow 2) isCompact_Icc,
    continuous_parametric_integral_of_continuous
    (f := fun z s => Y z s*X z s) (hs.mul hc) isCompact_Icc,
    continuous_parametric_integral_of_continuous
    (f := fun z s => Y z s^2) (hs.pow 2) isCompact_Icc⟩

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (B : PinnedGaussian μ)

theorem adapted_pos (i : Bool) {D u w : ℝ} (hw : |u|+w = 1) (hd : |D*u| ≤ π/3)
    (hD : D*w = 0) (ω : Ω) (hω : B.path ω (1/2) ≠ 0) :
    good (adaptedM i (compactArg D u w) (B.path ω)) := by
  have hβ := B.cont ω
  refine short_good i (by unfold incline; cases i <;> simp only
      [Bool.false_eq_true,if_false,if_true] <;> fun_prop) (by simp [incline,compactArg,B.pin0]) ?_
  by_cases hu : u = 0
  · have he : w = 1 := by simpa [hu] using hw
    have hf : D = 0 := by simpa [he] using hD
    refine ⟨1/2,by constructor <;> norm_num,?_⟩
    simpa [incline,compactArg,hu,he,hf,pi_pos] using hω
  · refine ⟨1,right_mem_Icc.mpr zero_le_one,?_⟩
    simp only [incline,compactArg,B.pin1,mul_zero,add_zero,zero_mul,sub_zero,mul_one,
      mul_neg,abs_neg,ne_eq,neg_eq_zero]
    exact ⟨hu,by linarith [pi_pos]⟩

def shortBase (i : Bool) (t r : ℝ) := if i then moveAngle t r else (0:ℝ)
def shortInc (i : Bool) (t r v : ℝ) := ctr i t r-t*v-shortBase i t r

theorem adapted_identity (i : Bool) {t : ℝ} (ht : 0 < t) (r v : ℝ) (β : ℝ → ℝ) :
    matrix (t/2) (shortBase i t r) (shortInc i t r v) β =
      stretch i (breadth t v) (adaptedM i (shortArgs t r v) β) := by
  have hd := breadth_pos ht v
  have he : Sew.angle (t/2) (shortBase i t r) (shortInc i t r v) β =
      fun s => axisBase i + breadth t v * incline i (shortArgs t r v) β s := by
    funext s
    have hh : √(t/2) = √t*√(1/2) := by rw [← sqrt_mul ht.le]; congr 1; ring
    unfold Sew.angle
    rw [hh]
    cases i <;> simp only [shortInc,shortBase,axisBase,ctr,moveAngle,shortArgs,incline,
      Bool.false_eq_true,if_false,if_true] <;> field_simp <;> ring
  rw [matrix,he,stretch_cov]
  rfl

end Trial
end Lift
end Vision
end BridgeSpectrum
