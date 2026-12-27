import DiffCondition
import PatchMoments

/-! Continuity of a rotating Gaussian density at a nondegenerate covariance, and of a finite product. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


open Pair.Rotating

theorem spatial_finite (T : ℝ) (M : Sym) (q : Point) : Sew.spatial T M q.1 q.2 ≠ ⊤ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

theorem spatial_continuity {X : Type*} [TopologicalSpace X] {T : ℝ} (ht : 0 < T)
    {M : X → Sym} {q : X → Point} {x : X} (hm : good (M x))
    (ha : Continuous (fun u => (M u).a)) (hb : Continuous (fun u => (M u).b))
    (hd : Continuous (fun u => (M u).d)) (hq : Continuous q) :
    ContinuousAt (fun u => Sew.spatial T (M u) (q u).1 (q u).2) x := by
  have hc : Continuous (fun u => (M u).det) :=
    (ha.mul hd).sub (hb.pow 2)
  have hn := hm.2.2
  have h₁ : ContinuousAt (fun u => 1/(π*T*√(M u).det)) x :=
    continuousAt_const.div (continuousAt_const.mul hc.continuousAt.sqrt) (by positivity)
  have hu : ContinuousAt (fun u => (dual (M u)).a) x :=
    hd.continuousAt.div hc.continuousAt hn.ne'
  have hv : ContinuousAt (fun u => (dual (M u)).b) x :=
    hb.neg.continuousAt.div hc.continuousAt hn.ne'
  have hw : ContinuousAt (fun u => (dual (M u)).d) x :=
    ha.continuousAt.div hc.continuousAt hn.ne'
  have h₂ : ContinuousAt (fun u => exp (-quadratic (dual (M u)) (q u).1 (q u).2 / T)) x := by
    unfold quadratic
    fun_prop
  exact ENNReal.Tendsto.mul (ENNReal.tendsto_ofReal h₁) (.inr ENNReal.ofReal_ne_top)
    (ENNReal.tendsto_ofReal h₂) (.inr ENNReal.ofReal_ne_top)

theorem one_continuity (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t) (y : Coord n)
    (w : Drivers n) (x : Cover n) (i : Fin n) (hg : good (pinnedBlocks hn t y x.1 w i)) :
    ContinuousAt (fun z : Cover n => Sew.spatial (2*t)
      (pinnedBlocks hn t y z.1 w i) (z.2 i).1 (z.2 i).2) x := by
  let B := pinned (angularDriver hn i)
  let φ := fun z : Cover n => Sew.angle (speed n t) (2*π*y i) (2*π*z.1 i) (B.path w)
  have he : Continuous (Function.uncurry φ) := by
    have h := B.cont w
    unfold φ Function.uncurry Sew.angle
    fun_prop
  have hh (g : ℝ → ℝ) (hc : Continuous g) :
      Continuous (fun z : Cover n => ∫ u in unitTime, g (φ z u)) :=
    continuous_parametric_integral_of_continuous (f := fun z u => g (φ z u))
      (hc.comp he) isCompact_Icc
  exact spatial_continuity (T := 2*t) (x := x) (M := fun z => covariance (φ z))
    (q := fun z : Cover n => z.2 i)
    (by positivity) hg (hh (fun r => cos r^2) (by fun_prop))
    (hh (fun r => sin r*cos r) (by fun_prop)) (hh (fun r => sin r^2) (by fun_prop))
    ((continuous_apply _).comp continuous_snd)

theorem pinWeight_continuity (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t) (y : Coord n)
    (w : Drivers n) (x : Cover n) (hg : ∀ i, good (pinnedBlocks hn t y x.1 w i)) :
    ContinuousAt (fun z : Cover n => pinWeight hn t y z.1 w z.2) x := by
  unfold ContinuousAt pinWeight spatialProduct
  refine ENNReal.tendsto_finset_prod_of_ne_top (x := 𝓝 x) (a := fun i =>
    Sew.spatial (2*t) (pinnedBlocks hn t y x.1 w i) (x.2 i).1 (x.2 i).2) (f := fun i (z : Cover n) =>
    Sew.spatial (2*t) (pinnedBlocks hn t y z.1 w i) (z.2 i).1 (z.2 i).2)
    univ (fun i _ => one_continuity hn ht y w x i (hg i)) (fun i _ => spatial_finite _ _ (x.2 i))

end Roots
end MaxwellNetwork
