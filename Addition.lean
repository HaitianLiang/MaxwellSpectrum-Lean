import Euler
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-! Multiplication law for the norm limits of backward Euler products. -/
noncomputable section
open Filter
open scoped Topology RealInnerProductSpace
namespace BridgeSpectrum
variable {D H : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {s t : ℝ}

namespace Form
variable [CompleteSpace D] [CompleteSpace H] (Q : Form D H)

theorem resolvent_identity (hs : 0 < s) (ht : 0 < t) :
    s • Q.R hs - t • Q.R ht = (s-t) • (Q.R hs * Q.R ht) := by
  apply ContinuousLinearMap.ext
  intro z
  have h : s • Q.solve hs z - t • Q.solve ht z - (s-t) • Q.solve hs (Q.R ht z) = 0 := by
    apply Q.uniqueness hs
    intro y
    simp only [map_sub,map_smul,inner_sub_left,real_inner_smul_left,
      ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    have h1 := Q.weak hs z y
    have h2 := Q.weak ht z y
    have h3 := Q.weak hs (Q.R ht z) y
    change ⟪Q.L (Q.solve hs z),Q.L y⟫ + _ = _ at h1
    change ⟪Q.L (Q.solve ht z),Q.L y⟫ + _ = _ at h2
    change ⟪Q.L (Q.solve hs (Q.R ht z)),Q.L y⟫ + _ = ⟪Q.L (Q.solve ht z),Q.L y⟫ at h3
    linear_combination s * h1 - s * h2 - (s-t) * h3
  have he := congrArg Q.L (sub_eq_zero.mp h)
  rw [map_sub,map_smul,map_smul,map_smul] at he
  exact he

theorem R_commute (hs : 0 < s) (ht : 0 < t) : Commute (Q.R hs) (Q.R ht) := by
  by_cases e : s = t
  · subst t; exact Commute.refl _
  apply smul_right_injective (H →L[ℝ] H) (sub_ne_zero.mpr e)
  dsimp only
  rw [← Q.resolvent_identity hs ht, ← neg_sub t s, neg_smul,← Q.resolvent_identity ht hs]
  abel

theorem step_compare (hs : 0 < s) (ht : 0 < t) (hu : 0 < s+t)
    {m : ℕ} (hm : 0 < m) :
    ‖Q.R hu ^ m * (1 - Q.R hs)‖ ≤ 2/(m:ℝ) := by
  let C := Q.R hu
  let A := Q.R hs
  have h : (s+t) • C - s • A = t • (C*A) := by
    simpa [C,A] using Q.resolvent_identity hu hs
  have he : (s+t) • (1-A) = (1-C) * (s • (1 : H →L[ℝ] H) + t • (1-A)) := by
    simp only [mul_add,mul_smul_comm,mul_one,mul_sub,one_mul,sub_mul]
    linear_combination (norm := module) h
  have hb : ‖1-A‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,one_mul]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sub_sq_real]
    have hp : ‖A x‖^2 ≤ ⟪x,A x⟫ := Q.positive hs x
    linarith [sq_nonneg ‖A x‖]
  have hf : ‖s • (1 : H →L[ℝ] H) + t • (1-A)‖ ≤ s+t := by
    apply (norm_add_le _ _).trans
    rw [norm_smul s (1 : H →L[ℝ] H),norm_smul t (1-A),Real.norm_of_nonneg hs.le,Real.norm_of_nonneg ht.le]
    exact add_le_add (mul_le_of_le_one_right hs.le ContinuousLinearMap.norm_id_le)
      (mul_le_of_le_one_right ht.le hb)
  change ‖C^m*(1-A)‖ ≤ _
  apply le_of_mul_le_mul_left _ hu
  rw [← Real.norm_of_nonneg hu.le, ← norm_smul (s+t) (C^m*(1-A)), ← mul_smul_comm,he,
      ← mul_assoc,Real.norm_of_nonneg hu.le,mul_comm (s+t)]
  exact (norm_mul_le _ _).trans
    (mul_le_mul (Q.smooth_step hu hm) hf (norm_nonneg _) (by positivity))

theorem local_error (hs : 0 < s) (ht : 0 < t) (hu : 0 < s+t) :
    Q.R hu - Q.R hs * Q.R ht = Q.R hu * (1-Q.R hs) * (1-Q.R ht) := by
  let C := Q.R hu
  let A := Q.R hs
  let B := Q.R ht
  have ha : (s+t) • C - s • A = t • (C*A) := by
    simpa [C,A] using Q.resolvent_identity hu hs
  have hb : (s+t) • C - t • B = s • (C*B) := by
    simpa [C,B] using Q.resolvent_identity hu ht
  have h1 := congrArg (fun Z : H →L[ℝ] H => Z * B) ha
  have h2 := congrArg (fun Z : H →L[ℝ] H => Z * A) hb
  have hc : Commute A B := Q.R_commute hs ht
  have sm (a : ℝ) (Z W : H →L[ℝ] H) : (a • Z)*W = a • (Z*W) := by ext; rfl
  simp only [sub_mul,sm,mul_assoc,← hc.eq] at h1 h2
  change C-A*B = C*(1-A)*(1-B)
  apply smul_right_injective (H →L[ℝ] H) hu.ne'
  simp only [mul_sub,mul_one,sub_mul,mul_assoc]
  linear_combination (norm := module) h1 + h2

end Form
end BridgeSpectrum
