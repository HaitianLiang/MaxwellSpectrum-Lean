import BellLimits

/-! At finite scaled angular speed the two long lifts have a common spatial limit and opposite exponential tilts. -/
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

def shortSpeed (i : Bool) (r v : ℝ) := if i then r-v else -r-v

theorem short_formula (i : Bool) (t r v : ℝ) : shortInc i t r v = t*shortSpeed i r v := by
  cases i <;> simp [shortInc,shortSpeed,shortBase,ctr,moveAngle] <;> ring

theorem draw_formula (i j : Bool) {t : ℝ} (ht : 0 < t) (r v : ℝ) :
    draw i j t r v = exp (tiltExp j v-t*(v^2+shortSpeed i r v^2)) * (√t/breadth t v) := by
  rw [draw,short_formula]
  have he : tiltExp j v - t*v^2 - (t*shortSpeed i r v)^2 / t =
      tiltExp j v - t*(v^2+shortSpeed i r v^2) := by field_simp; ring
  rw [he]

variable {T r v : ℕ → ℝ} {ρ b : ℝ}

theorem draw_limit (i j : Bool) (hp : ∀ n, 0 < T n) (ht : Tendsto T atTop (𝓝[>] 0))
    (hr : Tendsto r atTop (𝓝 ρ)) (hv : Tendsto v atTop (𝓝 b)) :
    Tendsto (fun n => draw i j (T n) (r n) (v n)) atTop (𝓝 (exp (tiltExp j b))) := by
  have hc : Continuous (fun z : Point => shortSpeed i z.1 z.2) := by
    cases i <;> unfold shortSpeed <;> simp only [Bool.false_eq_true,if_false,if_true] <;> fun_prop
  have hd : Continuous (tiltExp j) := by
    cases j <;> unfold tiltExp <;> simp only [Bool.false_eq_true,if_false,if_true] <;> fun_prop
  have hu := (hc.tendsto _).comp (hr.prodMk_nhds hv)
  have hw : Tendsto (fun n => √(T n)/breadth (T n) (v n)) atTop (𝓝 1) :=
    (continuous_snd.snd.fst.tendsto (compactArg 0 0 1)).comp (bounded_coordinates hp ht hr hv)
  have h₀ := (tendsto_nhdsWithin_iff.mp ht).1
  have h := (((hd.tendsto b).comp hv).sub (h₀.mul ((hv.pow 2).add (hu.pow 2)))).rexp.mul hw
  rw [zero_mul,sub_zero,mul_one] at h
  exact h.congr fun n => (draw_formula i j (hp n) _ _).symm

def originArgs := compactArg 0 0 1

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (B : PinnedGaussian μ)
    (i : Bool)

def frozen (y : Point) (z : Ω × Ω) :=
  2*ridge y.1*shortShape B i originArgs y z.2

theorem fixed_speed (hp : ∀ n, 0 < T n) (ht : Tendsto T atTop (𝓝[>] 0))
    (hr : Tendsto r atTop (𝓝 ρ)) (hv : Tendsto v atTop (𝓝 b))
    (y : Point) (z : Ω × Ω) (hz : B.path z.2 (1/2) ≠ 0) :
    Tendsto (fun n => rate (v n)*ensemble B i (T n) (r n) (v n) y z) atTop (𝓝 (frozen B i y z)) := by
  have hg : good (adaptedM i originArgs (B.path z.2)) :=
    adapted_pos B i (D := 0) (u := 0) (w := 1) (by norm_num) (by rw [zero_mul,abs_zero]; positivity)
      (by norm_num) _ hz
  have hs := short_limit B i (bounded_coordinates hp ht hr hv) y z.2 hg
  have h (j : Bool) : Tendsto (fun n => particle B i j (T n) (r n) (v n) y z) atTop
      (𝓝 (exp (tiltExp j b) * (ridge y.1 * shortShape B i originArgs y z.2))) := by
    have hl := long_limit B i j ht hr (angle_small ht hv)
      (by rw [abs_zero]; positivity) y z.1
    rw [long_zero] at hl
    exact (draw_limit i j hp ht hr hv).mul (hl.mul hs)
  have he := ((rate_smooth.continuous.tendsto b).comp hv).mul ((h true).add (h false))
  have hid : rate b * (exp (tiltExp true b) * (ridge y.1 * shortShape B i originArgs y z.2) +
      exp (tiltExp false b) * (ridge y.1 * shortShape B i originArgs y z.2)) = frozen B i y z := by
    have hp' := (cosh_pos (π*b)).ne'
    rw [rate,inv_mul_eq_div,div_eq_iff hp',Real.cosh_eq]
    simp only [frozen,tiltExp,Bool.false_eq_true,if_false,if_true]
    ring
  rw [hid] at he
  exact he

end Trial
end Lift
end Vision
end BridgeSpectrum
