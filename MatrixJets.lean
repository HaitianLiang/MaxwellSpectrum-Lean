import JetAlgebra

/-! Uniform angular derivative bounds and pathwise nonsingularity. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
open Pair.Rotating

namespace Sew
open scoped ENNReal

namespace Regularity
open Metric

def θL : Pose →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
def xL : Pose →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
def yL : Pose →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
def inc (a : ℝ) (n : ℤ) (z : Pose) := winding (z.2.2-a) n
def cov (t a : ℝ) (β : ℝ → ℝ) (n : ℤ) (z : Pose) := matrix t a (inc a n z) β
def trigCost := 1*(1+‖θL‖)^2
def entryCost := 4*trigCost*trigCost
def detCost := 4*entryCost*entryCost + 4*entryCost*entryCost

theorem phase (t a : ℝ) (β : ℝ → ℝ) (n : ℤ) (z : Pose) {u : ℝ} (hu : u ∈ unitTime) :
    Jet (fun y => cos (angle t a (inc a n y) β u)) z trigCost ∧
    Jet (fun y => sin (angle t a (inc a n y) β u)) z trigCost := by
  let f := fun y => angle t a (inc a n y) β u
  have e : f = fun y => (u • θL) y + (a+(-a+n*π)*u+√t*β u) := by
    ext y
    change a + (y.2.2-a+n*π)*u+√t*β u = u*y.2.2 + _
    ring
  have hc : ContDiff ℝ 2 f := by rw [e]; exact (u • θL).contDiff.add contDiff_const
  have ed : fderiv ℝ f = fun _ => u • θL := by
    rw [e]; ext1
    rw [fderiv_add_const, ContinuousLinearMap.fderiv]
  have b : ‖fderiv ℝ f z‖ ≤ ‖θL‖ := by
    rw [ed]; refine (norm_smul u θL).le.trans ?_
    rw [Real.norm_of_nonneg hu.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hu.2
  have c : ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ ‖θL‖ := by
    rw [ed,fderiv_const_apply]
    exact (norm_zero (E := Pose →L[ℝ] Pose →L[ℝ] ℝ)).le.trans (norm_nonneg _)
  constructor
  · refine compose (d := fun w => -sin w) hc b c hc.cos (fun y => Real.hasDerivAt_cos _)
      (Real.hasDerivAt_sin _).neg ?_ ?_ ?_
    all_goals simp only [norm_neg, Real.norm_eq_abs]; first | apply abs_cos_le_one | apply abs_sin_le_one
  · refine compose (d := cos) hc b c hc.sin (fun y => Real.hasDerivAt_sin _)
      (Real.hasDerivAt_cos _) ?_ ?_ ?_
    all_goals simp only [norm_neg, Real.norm_eq_abs]; first | apply abs_cos_le_one | apply abs_sin_le_one

theorem integ_entry {F : ℝ → Pose → ℝ} (hf : ∀ z, Continuous (fun u => F u z))
    (h : ∀ u ∈ unitTime, ∀ z, Jet (F u) z entryCost) (z : Pose) :
    Jet (fun y => ∫ u in unitTime, F u y) z entryCost := by
  have he := integrated_jet (F := F) (μ := volume.restrict unitTime)
    (fun y => (hf y).aestronglyMeasurable) (W := fun _ => entryCost) (integrable_const _)
    ((ae_restrict_mem measurableSet_Icc).mono h) z
  simpa [unitTime, setIntegral_const,Real.volume_real_Icc] using he

theorem entries (t a : ℝ) {β : ℝ → ℝ} (hc : Continuous β) (n : ℤ) (z : Pose) :
    Jet (fun y => (cov t a β n y).a) z entryCost ∧
    Jet (fun y => (cov t a β n y).b) z entryCost ∧
    Jet (fun y => (cov t a β n y).d) z entryCost := by
  unfold cov matrix covariance
  simp only [sq]
  refine ⟨integ_entry ?_ ?_ z,integ_entry ?_ ?_ z,integ_entry ?_ ?_ z⟩
  · intro y; unfold angle; fun_prop
  · intro u hu v; exact (phase t a β n v hu).1.mul (phase t a β n v hu).1
  · intro y; unfold angle; fun_prop
  · intro u hu v; exact (phase t a β n v hu).2.mul (phase t a β n v hu).1
  · intro y; unfold angle; fun_prop
  · intro u hu v; exact (phase t a β n v hu).2.mul (phase t a β n v hu).2

theorem det_jet (t a : ℝ) {β : ℝ → ℝ} (hc : Continuous β) (n : ℤ) (z : Pose) :
    Jet (fun y => (cov t a β n y).det) z detCost := by
  obtain ⟨h,g,k⟩ := entries t a hc n z
  simpa only [Sym.det,sq] using (h.mul k).sub (g.mul g)


theorem delta (t a : ℝ) {β : ℝ → ℝ} (hc : Continuous β) (v u : ℝ) :
    (matrix t a u β).det - (matrix t a v β).det ≤ (1+detCost)*|u-v| := by
  let f := fun z => (cov t a β 0 z).det
  have hf : ∀ z, Jet f z detCost := det_jet t a hc 0
  let x := target (v+a)
  let y := target (u+a)
  have he : f y = (matrix t a u β).det := by simp [f,y,cov,inc,winding,target]
  have he' : f x = (matrix t a v β).det := by simp [f,x,cov,inc,winding,target]
  have hn : ‖y-x‖ = |u-v| := by
    simp [y,x,target,Prod.norm_def,Real.norm_eq_abs, max_eq_right (abs_nonneg (u-v))]
  rw [← he, ← he']
  have h := (convex_univ : Convex ℝ (univ : Set Pose)).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) (f := f) (fun z _ => d₁ (hf z).smooth z) (fun z _ => (hf z).fst)
    (mem_univ x) (mem_univ y)
  rw [hn, Real.norm_eq_abs] at h
  exact (le_abs_self _).trans (h.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)))

end Regularity

end Sew

end Lift
end Vision
end BridgeSpectrum

