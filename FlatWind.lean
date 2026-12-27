import OverlapMean

/-! Uniform angular winding comparison, including both endpoints of each limiting sector. -/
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

open Radial

def latticeFee (R : ℝ) := exp ((1+π*R)^2) * ∑' n : ℤ, exp (-|(n:ℝ)|)

theorem lattice_pos (R : ℝ) : 0 < latticeFee R := by
  have hs : Summable (fun n : ℤ => exp (-|(n:ℝ)|)) := by simpa using weighted_sum 0
  exact mul_pos (exp_pos _) (hs.tsum_pos (fun n => (exp_pos _).le) 0 (exp_pos _))

variable {T R r b : ℝ}

theorem shifted_cost (ht : 0 < T) (hu : T ≤ 1) (hr : |r| ≤ R) (hb : |b| ≤ π/2) (j : ℤ) :
    -(winding (b+T*r) j)^2/T ≤ -(b+T*r)^2/T+(1+π*R)^2 + -|(j:ℝ)| := by
  let n := (j:ℝ)
  have hn : 0 ≤ n^2-|n| := by
    have hm : |n| = 0 ∨ 1 ≤ |n| := by
      have h : |j| = 0 ∨ 1 ≤ |j| := by have := abs_nonneg j; omega
      unfold n
      exact_mod_cast h
    rw [← sq_abs]
    rcases hm with h|h <;> nlinarith
  have h₁ : -((π/2)*|n|) ≤ b*n := by
    have hl : |b*n| ≤ π/2*|n| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)
    exact (abs_le.mp hl).1
  have h₂ : -(R*|n|) ≤ r*n := by
    have hl : |r*n| ≤ R*|n| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hr (abs_nonneg _)
    exact (abs_le.mp hl).1
  have h₃ : T*(n^2-|n|) ≤ π^2*(n^2-|n|) :=
    mul_le_mul_of_nonneg_right (by nlinarith [Real.pi_gt_three]) hn
  have h₄ : T*|n|^2 = T*n^2 := by rw [sq_abs]
  have h₅ := mul_nonneg ht.le (sq_nonneg (|n|-(1+π*R)))
  change -((b+T*r)+n*π)^2/T ≤ -(b+T*r)^2/T+(1+π*R)^2 + -|n|
  rw [div_le_iff₀ ht,add_mul,add_mul,div_mul_cancel₀ _ ht.ne']
  linarith only [mul_le_mul_of_nonneg_left h₁ pi_pos.le,
    mul_le_mul_of_nonneg_left h₂ (mul_pos pi_pos ht).le,h₃,h₄,h₅]

theorem shifted_sum (ht : 0 < T) (hu : T ≤ 1) (hr : |r| ≤ R) (hb : |b| ≤ π/2) :
    (∑' j : ℤ, kernel1 T (winding (b+T*r) j)) ≤
      ENNReal.ofReal ((√(π*T))⁻¹ * exp (-(b+T*r)^2/T) * latticeFee R) := by
  have hs : Summable (fun n : ℤ => exp (-|(n:ℝ)|)) := by simpa using weighted_sum 0
  rw [latticeFee,← tsum_mul_left,← tsum_mul_left,ENNReal.ofReal_tsum_of_nonneg
    (fun n => by positivity) ((hs.mul_left (exp ((1+π*R)^2))).mul_left _)]
  refine ENNReal.tsum_le_tsum fun j => ?_
  apply ENNReal.ofReal_le_ofReal
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← exp_add,← exp_add,← add_assoc]
  exact exp_le_exp.mpr (shifted_cost ht hu hr hb j)

end Trial
end Lift
end Vision
end BridgeSpectrum
