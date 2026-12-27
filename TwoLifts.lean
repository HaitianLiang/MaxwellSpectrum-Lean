import NormalBell

/-! Pointwise comparison with two long windings and the central short winding. No spatial average has been taken. -/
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

def tiltExp (j : Bool) (v : ℝ) := if j then π*v else -(π*v)
def draw (i j : Bool) (t r v : ℝ) :=
  exp (tiltExp j v-t*v^2-(shortInc i t r v)^2/t)*(√t/breadth t v)

theorem draw_pos (i j : Bool) {t : ℝ} (ht : 0 < t) (r v : ℝ) :
    0 < draw i j t r v := mul_pos (exp_pos _) (div_pos (sqrt_pos_of_pos ht) (breadth_pos ht v))

def rawScale (t : ℝ) := massUnit t*(t*√t)

theorem draw_exact (i j : Bool) {t : ℝ} (ht : 0 < t) (r v : ℝ) :
    ENNReal.ofReal (draw i j t r v) * (ENNReal.ofReal t * ENNReal.ofReal (t*breadth t v)) =
      ENNReal.ofReal (rawScale t) * (kernel1 t (longInc j t v) * kernel1 t (shortInc i t r v)) := by
  have hD := breadth_pos ht v
  have hp : 0 < rawScale t := mul_pos (unit_pos ht) (by positivity)
  rw [kernel1,kernel1,← ENNReal.ofReal_mul ht.le,← ENNReal.ofReal_mul (draw_pos _ _ ht _ _).le,
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul hp.le]
  congr 1
  have he : exp (tiltExp j v-t*v^2-(shortInc i t r v)^2/t) =
      exp ((π/2)^2/t) * exp (-(longInc j t v)^2/t) * exp (-(shortInc i t r v)^2/t) := by
    rw [← exp_add,← exp_add]
    congr 1
    cases j <;> simp only [tiltExp,longInc,polar,Bool.false_eq_true,if_true,if_false] <;>
      field_simp <;> ring
  rw [draw,he,rawScale,massUnit]
  have hs : 0 < √(π*t) := by positivity
  field_simp
  ring_nf
  rw [sq_sqrt pi_pos.le,show (√t)^3 = t*√t by rw [pow_succ,sq_sqrt ht.le]]
  ring

theorem two_winds (t r v : ℝ) (q : Point) :
    single B t (longBase i t r) (longInc true t v) q +
    single B t (longBase i t r) (longInc false t v) q ≤
      series B t (longBase i t r) (ctr i t r-t*v) q := by
  let f := fun j => single B t (longBase i t r)
    (winding (ctr i t r-t*v-longBase i t r) j) q
  let j : ℤ := if i then 0 else 1
  have ha : longInc true t v = winding (ctr i t r-t*v-longBase i t r) j := by
    cases i <;> simp [j,longInc,polar,ctr,longBase,moveAngle,winding]
    ring
  have hb : longInc false t v = winding (ctr i t r-t*v-longBase i t r) (j-1) := by
    cases i <;> simp [j,longInc,polar,ctr,longBase,moveAngle,winding] <;> ring
  rw [ha,hb]
  have h := ENNReal.sum_le_tsum (f := f) ({j,j-1} : Finset ℤ)
  rw [Finset.sum_pair (by omega : j ≠ j-1)] at h
  exact h

theorem one_wind (t r v : ℝ) (q : Point) :
    single B t (shortBase i t r) (shortInc i t r v) q ≤
      series B t (shortBase i t r) (ctr i t r-t*v) q := by
  simpa [shortInc,winding] using ENNReal.le_tsum (f := fun j =>
    single B t (shortBase i t r) (winding (ctr i t r-t*v-shortBase i t r) j) q) (0:ℤ)

variable [IsProbabilityMeasure μ] {h : Twice B}

theorem signal_identity (p : Parameters (explicitKernel B h)) (y : Point) (v : ℝ) :
    ENNReal.ofReal (signalAt p i y v) =
    ENNReal.ofReal (rawScale p.T) *
      (series B p.T (longBase i p.T p.tilt) (ctr i p.T p.tilt-p.T*v) (place i p.T y) *
       series B p.T (shortBase i p.T p.tilt) (ctr i p.T p.tilt-p.T*v) (place i p.T y)) := by
  let z := pose (place i p.T y) (ctr i p.T p.tilt-p.T*v)
  let L := transition B (p.T/2) (target 0) z
  let S := transition B (p.T/2) (target p.angle) z
  have hd := denom_pos p
  have he : signalAt p i y v = rawScale p.T * (L.toReal*S.toReal) := by
    change massUnit p.T * denom p * (p.T*√p.T)*((denom p)⁻¹*(L.toReal*S.toReal)) = _
    unfold rawScale
    field_simp; ring
  have hp : 0 < rawScale p.T := mul_pos (unit_pos p.time)
    (mul_pos p.time (sqrt_pos_of_pos p.time))
  rw [he,ENNReal.ofReal_mul hp.le,ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (show L ≠ ⊤ from transition_finite B h (half_pos p.time) _ _),
    ENNReal.ofReal_toReal (show S ≠ ⊤ from transition_finite B h (half_pos p.time) _ _)]
  unfold L S z
  rw [series_chart,series_chart]
  cases i <;> simp only [longBase,shortBase,Bool.false_eq_true,if_false,if_true,
    moveAngle,Parameters.angle,mul_comm]

end Trial
end Lift
end Vision
end BridgeSpectrum
