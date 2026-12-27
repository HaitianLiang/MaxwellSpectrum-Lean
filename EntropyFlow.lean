import HeatRatio
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Concrete heat interpolation on the visual bundle. The parabolic identities are kept explicit. -/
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

open Radial
structure Derivatives where
  x : ℝ
  v : ℝ
  y : ℝ
  xx : ℝ
  xv : ℝ
  vv : ℝ
  yv : ℝ
  xy : ℝ

def logData (k : Pose → ℝ) (z : Pose) : Derivatives :=
  let X := direction 0 z
  let V := direction 1 z
  let W := Y z
  let l := fun p => log (k p)
  let d := fderiv ℝ l z
  let b := fderiv ℝ (fderiv ℝ l) z
  ⟨d X,d V,d W,b X X,b X V,b V V,b W V,b X W⟩

def gamma (d : Derivatives) := d.x^2 + d.v^2
def extra (d : Derivatives) := d.x^2 + d.y^2
def iter (d : Derivatives) :=
  d.xx^2 + d.xv^2 + (d.xv+d.y)^2 + d.vv^2 + 2*d.x*d.yv - d.x^2 - 2*d.v*d.xy
def iterExtra (d : Derivatives) := d.xx^2 + d.xy^2 + d.xv^2 + d.yv^2

theorem curvature (d : Derivatives) {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1) :
    s * extra d ≤ 2*s*iter d + s^2*iterExtra d + 7*gamma d := by
  unfold extra iter iterExtra gamma
  linarith only [sq_nonneg (s*d.yv+2*d.x),sq_nonneg (s*d.xy-2*d.v),
    mul_nonneg hs (sq_nonneg (2*d.xv+d.y)),
    mul_nonneg hs (sq_nonneg d.xx),mul_nonneg hs (sq_nonneg d.vv),
    sq_nonneg (s*d.xx),sq_nonneg (s*d.xv),
    mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg d.x),sq_nonneg d.v]

theorem interpolate {s : ℝ} (hs : 0 < s) {F P Q H J : ℝ → ℝ}
    (hc : ContinuousOn F (Icc 0 s)) (hp : ContinuousOn P (Icc 0 s))
    (hq : ContinuousOn Q (Icc 0 s))
    (h : ∀ u ∈ Ioo 0 s, HasDerivAt F (P u) u ∧ HasDerivAt P (2*H u) u ∧
      HasDerivAt Q (2*J u) u ∧ (s-u)*Q u ≤ 2*(s-u)*H u+(s-u)^2*J u+7*P u) :
    s*P 0 + s^2/2*Q 0 ≤ 8*(F s-F 0) := by
  let L := fun u => (s-u)*P u + (s-u)^2/2*Q u + 8*F u
  have hL : ContinuousOn L (Icc 0 s) :=
    (((continuousOn_const.sub continuousOn_id).mul hp).add
      (((continuousOn_const.sub continuousOn_id).pow 2).div_const 2 |>.mul hq)).add (continuousOn_const.mul hc)
  have hd (u : ℝ) (hu : u ∈ interior (Icc 0 s)) : DifferentiableAt ℝ L u ∧ 0 ≤ deriv L u := by
    rw [interior_Icc] at hu
    obtain ⟨a,b,c,d⟩ := h u hu
    have h₁ := (hasDerivAt_id' u).const_sub s
    have he := ((h₁.mul b).add (((h₁.pow 2).div_const 2).mul c)).add (a.const_mul 8)
    refine ⟨he.differentiableAt,?_⟩
    unfold L
    rw [he.deriv]
    norm_num
    linarith
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc _ _) hL
    (fun u hu => (hd u hu).1.differentiableWithinAt) (fun u hu => (hd u hu).2)
  have he := hm (left_mem_Icc.mpr hs.le) (right_mem_Icc.mpr hs.le) hs.le
  simp only [L,sub_zero,sub_self,mul_zero,zero_mul,zero_pow,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_div,zero_add] at he
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (B : PinnedGaussian μ)

def flow (z : Pose) (u : ℝ) : Measure Pose :=
  if u = 0 then Measure.dirac z else base.withDensity (transition B (2*u) z)
def legAt (t d u : ℝ) := profile B (t-2*u) d
def integrand (t d u : ℝ) (g : Derivatives → ℝ) (y : Pose) :=
  legAt B t d u y * g (logData (legAt B t d u) y)
def average (t d : ℝ) (z : Pose) (g : Derivatives → ℝ) (u : ℝ) :=
  ∫ y, integrand B t d u g y ∂flow B z u
def entropy (t d : ℝ) (z : Pose) (u : ℝ) :=
  ∫ y, legAt B t d u y * log (legAt B t d u y) ∂flow B z u

/-- These are identities for a specific heat flow. No differentiability in time
or heat equation is asserted by the spatial regularity theorem. -/
structure FlowLaw (t d : ℝ) (z : Pose) : Prop where
  cF : ContinuousOn (entropy B t d z) (Icc 0 (t/4))
  cP : ContinuousOn (average B t d z gamma) (Icc 0 (t/4))
  cQ : ContinuousOn (average B t d z extra) (Icc 0 (t/4))
  int : ∀ u ∈ Ioo 0 (t/4), ∀ g ∈ ({gamma,extra,iter,iterExtra} : Set (Derivatives → ℝ)),
    Integrable (integrand B t d u g) (flow B z u)
  first : ∀ u ∈ Ioo 0 (t/4), HasDerivAt (entropy B t d z) (average B t d z gamma u) u
  second : ∀ u ∈ Ioo 0 (t/4), HasDerivAt (average B t d z gamma) (2*average B t d z iter u) u
  third : ∀ u ∈ Ioo 0 (t/4), HasDerivAt (average B t d z extra) (2*average B t d z iterExtra u) u

end Regularity

end Sew

end Lift
end Vision
end BridgeSpectrum

