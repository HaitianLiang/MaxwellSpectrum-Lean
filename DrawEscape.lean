import DrawBounds

/-! The wider reciprocal factor still leaves exponential growth along escaping directions. -/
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

theorem draw_growth (R : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    (exp (-penalty R)*((π/8)^2/4))*x ≤ exp (π/8*x-penalty R)*(1/(1+x)) := by
  have hx' : 0 ≤ x := by linarith
  have hu : 0 ≤ π/8*x := by positivity
  have hh : (π/8)^2/4*x*(1+x) ≤ exp (π/8*x) := by
    have hs : x*(1+x) ≤ 2*x^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg (π/8)),
      Real.quadratic_le_exp_of_nonneg hu,hu]
  rw [← mul_div_assoc (exp (π/8*x-penalty R)),mul_one,le_div_iff₀ (by positivity),sub_eq_add_neg,exp_add]
  linarith only [mul_le_mul_of_nonneg_left hh (exp_pos (-penalty R)).le]

variable {T r v : ℕ → ℝ} {ρ : ℝ}

theorem draw_escape (i : Bool) (hp : ∀ n, 0 < T n) (ht : Tendsto T atTop (𝓝[>] 0))
    (hr : Tendsto r atTop (𝓝 ρ)) (hv : ∀ n, |T n*v n| ≤ π/3)
    (hd : Tendsto (fun n => |v n|) atTop atTop) :
    Tendsto (fun n => rate (v n/8)*(draw i true (T n) (r n) (v n) +
      draw i false (T n) (r n) (v n))) atTop atTop := by
  let R := |ρ|+1
  have h : 0 < exp (-penalty R)*((π/8)^2/4) := by positivity
  refine tendsto_atTop_mono' atTop ?_ (hd.const_mul_atTop h)
  filter_upwards [hd.eventually (eventually_ge_atTop 1),
    (tendsto_nhdsWithin_iff.mp ht).1.eventually (gt_mem_nhds zero_lt_one),
    hr.abs.eventually (gt_mem_nhds (show |ρ| < R by unfold R; linarith))] with n hn hu hw
  exact (draw_growth R hn).trans (draw_bound i (hp n) hu.le hw.le (hv n))

end Trial
end Lift
end Vision
end BridgeSpectrum
