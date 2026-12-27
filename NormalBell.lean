import ShortArgs

/-! Normalized Gaussian factors for the smooth and singular legs, with their exact spatial Jacobians. -/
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

def bell (M : Sym) (x y : ℝ) := 1/(π*√M.det)*exp (-quadratic (dual M) x y)

theorem bell_nn (M : Sym) (x y : ℝ) : 0 ≤ bell M x y := by unfold bell; positivity

theorem bell_pos {M : Sym} (h : 0 < M.det) (x y : ℝ) : 0 < bell M x y := by
  unfold bell; positivity

theorem bell_spatial (M : Sym) (x y : ℝ) : ENNReal.ofReal (bell M x y) = spatial 1 M x y := by
  simp only [spatial,bell,mul_one,div_one,ENNReal.ofReal_mul (by positivity : 0 ≤ 1/(π*√M.det))]

theorem bell_limit {m : ℕ → Sym} {M : Sym} {x y : ℕ → ℝ} {a b : ℝ}
    (h₁ : Tendsto (fun n => (m n).a) atTop (𝓝 M.a))
    (h₂ : Tendsto (fun n => (m n).b) atTop (𝓝 M.b))
    (h₃ : Tendsto (fun n => (m n).d) atTop (𝓝 M.d)) (hd : 0 < M.det)
    (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) :
    Tendsto (fun n => bell (m n) (x n) (y n)) atTop (𝓝 (bell M a b)) := by
  have hg : Tendsto (fun n => (m n).det) atTop (𝓝 M.det) :=
    (h₁.mul h₃).sub (h₂.pow 2)
  have hh := (tendsto_const_nhds (x := (1:ℝ))).div (hg.sqrt.const_mul π)
    (mul_pos pi_pos (sqrt_pos_of_pos hd)).ne'
  have hq := (((h₃.div hg hd.ne').mul (hx.pow 2)).add
    ((((h₂.neg.div hg hd.ne').const_mul 2).mul hx).mul hy)).add ((h₁.div hg hd.ne').mul (hy.pow 2))
  exact hh.mul hq.neg.rexp

def longBase (i : Bool) (t r : ℝ) := if i then (0:ℝ) else moveAngle t r
def polar (j : Bool) := if j then π/2 else -(π/2)
def longInc (j : Bool) (t v : ℝ) := polar j-t*v

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (B : PinnedGaussian μ) (i : Bool)

def longBell (j : Bool) (t r v : ℝ) (y : Point) (ω : Ω) :=
  let u := adapt i y.1 (√t*y.2)
  bell (matrix (t/2) (longBase i t r) (longInc j t v) (B.path ω)) u.1 u.2

def shortBell (t r v : ℝ) (y : Point) (ω : Ω) :=
  let z := shortArgs t r v
  bell (adaptedM i z (B.path ω)) y.1 (z.2.2.1*y.2)

theorem place_coords {t : ℝ} (ht : 0 < t) (y : Point) :
    let u := adapt i y.1 (√t*y.2)
    place i t y = (√t*u.1,√t*u.2) := by
  cases i <;> simp [place,adapt,← mul_assoc,← pow_two,sq_sqrt ht.le]

theorem long_exact (j : Bool) {t : ℝ} (ht : 0 < t) (r v : ℝ) (y : Point) (ω : Ω) :
    ENNReal.ofReal (longBell B i j t r v y ω) =
      ENNReal.ofReal t * plane B t (longBase i t r) (longInc j t v) (place i t y) ω := by
  simp only [longBell,bell_spatial,plane,place_coords i ht,unit_spatial ht]

theorem short_exact {t : ℝ} (ht : 0 < t) (r v : ℝ) (y : Point) (ω : Ω) :
    ENNReal.ofReal (shortBell B i t r v y ω) = ENNReal.ofReal (t*breadth t v) *
      plane B t (shortBase i t r) (shortInc i t r v) (place i t y) ω := by
  let D := breadth t v
  have hd : 0 < D := breadth_pos ht _
  let M := adaptedM i (shortArgs t r v) (B.path ω)
  simp only [shortBell,bell_spatial,plane,place_coords i ht,adapted_identity i ht]
  rw [ENNReal.ofReal_mul ht.le,mul_comm (ENNReal.ofReal t),mul_assoc,unit_spatial ht]
  have he := stretch_spatial i hd M y.1 (√t/D*y.2)
  rw [← mul_assoc D,mul_div_cancel₀ _ hd.ne'] at he
  exact he.symm

end Trial
end Lift
end Vision
end BridgeSpectrum
