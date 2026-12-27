import LocalCover
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! The exact resistance lower bound on each vertical line for general smooth tests. -/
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

variable {K : Kernel Pose} (p : Parameters K) (f : smooth)
    (hK : SmoothKernel K)

def resistance (q : Point) (a b : ℝ) :=
  ∫ x in a..b, (p.density (pose q x))⁻¹

def lineCost (q : Point) (a b : ℝ) :=
  (f.val (pose q b)-f.val (pose q a))^2 / resistance p q a b

def vEnergy (z : Pose) := p.density z * (differentiate 1 f.val z)^2

theorem pose_cont (q : Point) : Continuous (pose q) := by unfold pose; fun_prop

theorem vertical_FTC (q : Point) (t : ℝ) :
    HasDerivAt (fun x => f.val (pose q x)) (differentiate 1 f.val (pose q t)) t := by
  have hd : HasDerivAt (pose q) (0,0,1) t :=
    (hasDerivAt_const t q.1).prodMk ((hasDerivAt_const t q.2).prodMk (hasDerivAt_id' t))
  have h := ((test_C1 f).differentiable le_rfl _).hasFDerivAt.comp_hasDerivAt t hd
  simpa only [differentiate,direction,one_ne_zero,if_false,Function.comp_def] using h

theorem vertical_period (q : Point) (t : ℝ) :
    differentiate 1 f.val (pose q (t+π)) = differentiate 1 f.val (pose q t) := by
  have hh := (vertical_FTC f q (t+π)).comp t ((hasDerivAt_id' t).add_const π)
  have he : (fun x => f.val (pose q x)) ∘ (fun x => x+π) =
      (fun x => f.val (pose q x)) := funext fun x => f.property.2.1 (pose q x)
  rw [he,mul_one] at hh
  exact hh.unique (vertical_FTC f q t)

include hK

theorem vertical_cont : Continuous (vEnergy p f) :=
  (p.weight hK).C1.continuous.mul ((continuous_diff (test_C1 f) 1).pow 2)

theorem resistance_pos (q : Point) {a b : ℝ} (hab : a < b) : 0 < resistance p q a b := by
  have hc := ((p.weight hK).C1.continuous.comp (pose_cont q)).inv₀
    (fun x => (p.density_pos (pose q x)).ne')
  exact intervalIntegral.integral_pos hab hc.continuousOn
    (fun x _ => (inv_pos.mpr (p.density_pos (pose q x))).le)
    ⟨a,⟨le_rfl,hab.le⟩,inv_pos.mpr (p.density_pos _)⟩

theorem line_inequality (q : Point) {a b : ℝ} (hab : a < b) :
    lineCost p f q a b ≤ ∫ x in a..b, vEnergy p f (pose q x) := by
  let D := f.val (pose q b)-f.val (pose q a)
  let R := resistance p q a b
  have hp : 0 < R := resistance_pos p hK q hab
  let m := D/R
  let w := fun x => (p.density (pose q x))⁻¹
  let g := fun x => differentiate 1 f.val (pose q x)
  let e := fun x => vEnergy p f (pose q x)
  have hc : Continuous w := ((p.weight hK).C1.continuous.comp (pose_cont q)).inv₀
    (fun _ => (p.density_pos _).ne')
  have hg : Continuous g := (continuous_diff (test_C1 f) 1).comp (pose_cont q)
  have he : Continuous e := (vertical_cont p f hK).comp (pose_cont q)
  have h : (∫ x in a..b, (2*m)*g x) ≤ ∫ x in a..b, e x + m^2*w x := by
    refine intervalIntegral.integral_mono_on hab.le ((continuous_const.mul hg).intervalIntegrable _ _)
      ((he.add (continuous_const.mul hc)).intervalIntegrable _ _) ?_
    intro x _
    have hw := p.density_pos (pose q x)
    change 2*m*g x ≤ p.density (pose q x)*g x^2 + m^2*(p.density (pose q x))⁻¹
    rw [← div_eq_mul_inv,← sub_le_iff_le_add',le_div_iff₀ hw]
    linarith only [sq_nonneg (p.density (pose q x)*g x-m)]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
    (he.intervalIntegrable _ _) ((continuous_const.mul hc).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => vertical_FTC f q x) (hg.intervalIntegrable _ _)] at h
  change 2*m*D ≤ (∫ x in a..b, e x)+m^2*R at h
  change D^2/R ≤ (∫ x in a..b, e x)
  have hid : D^2/R = 2*m*D - m^2*R := by unfold m; field_simp; ring
  rw [hid]
  linarith only [h]

end Trial
end Lift
end Vision
end BridgeSpectrum
