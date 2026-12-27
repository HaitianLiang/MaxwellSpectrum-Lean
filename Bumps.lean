import Vision
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Spatial cutoffs on the projective chart and bounds on their derivatives. -/
noncomputable section
open MeasureTheory Real Filter Set Metric
open scoped Topology ContDiff
namespace BridgeSpectrum
namespace Vision

def bump : ContDiffBump (0:ℝ) := ⟨1,2,one_pos,by norm_num⟩
def profile (x : Pose) : ℝ := bump x.1 * bump x.2.1

theorem profile_smooth : ContDiff ℝ ∞ profile := by
  have hf : ContDiff ℝ ∞ (bump : ℝ → ℝ) := bump.contDiff
  exact (hf.comp contDiff_fst).mul (hf.comp (contDiff_fst.comp contDiff_snd))

theorem profile_unit (x : Pose) : 0 ≤ profile x ∧ profile x ≤ 1 :=
  ⟨mul_nonneg bump.nonneg bump.nonneg,
    (mul_le_of_le_one_right bump.nonneg bump.le_one).trans bump.le_one⟩

theorem profile_zero (x : Pose) (hx : 2 < radius x) : profile x = 0 := by
  unfold profile
  rcases lt_max_iff.mp hx with h|h
  · rw [bump.zero_of_le_dist (x := x.1) (by rw [dist_zero_right]; exact h.le),zero_mul]
  · rw [bump.zero_of_le_dist (x := x.2.1) (by rw [dist_zero_right]; exact h.le),mul_zero]

theorem profile_at_zero : profile 0 = 1 := by
  have h : bump 0 = 1 := bump.one_of_mem_closedBall (by simp [bump])
  change bump 0 * bump 0 = 1
  rw [h,mul_one]

theorem profile_gradient :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Pose, ‖x.2.2‖ ≤ π → ‖fderiv ℝ profile x‖ ≤ C := by
  have hd := profile_smooth.continuous_fderiv (by simp)
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : Pose) π).exists_bound_of_continuousOn
    hd.continuousOn
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro x hx
  by_cases hb : 2 < radius x
  · have hc : Continuous radius := by unfold radius; fun_prop
    have he : profile =ᶠ[𝓝 x] fun _ => (0:ℝ) :=
      ((hc.tendsto x).eventually (lt_mem_nhds hb)).mono fun y hy => profile_zero y hy
    rw [he.fderiv_eq,fderiv_const,Pi.zero_apply,norm_zero]
    exact le_max_right _ _
  apply le_trans (hC x _) (le_max_left _ _)
  rw [mem_closedBall,dist_zero_right,Prod.norm_def,Prod.norm_def]
  have hp := max_le_iff.mp (le_of_not_gt hb : max ‖x.1‖ ‖x.2.1‖ ≤ 2)
  have hπ : 2 ≤ π := by linarith [Real.pi_gt_three]
  exact max_le (hp.1.trans hπ) (max_le (hp.2.trans hπ) hx)

theorem direction_bound (i : Fin 2) (x : Pose) : ‖direction i x‖ ≤ 1 := by
  have h1 := Real.abs_cos_le_one x.2.2
  have h2 := Real.abs_sin_le_one x.2.2
  fin_cases i <;> simp [direction,Prod.norm_def,Real.norm_eq_abs,h1,h2]

def shrink (n : ℕ) : ℝ := 1/((n:ℝ)+1)
theorem shrink_pos (n : ℕ) : 0 < shrink n := by unfold shrink; positivity
theorem shrink_le (n : ℕ) : shrink n ≤ 1 := by
  unfold shrink
  exact div_le_one_of_le₀ (by simp) (by positivity)
theorem shrink_limit : Tendsto shrink atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

def cutoff (n : ℕ) : smooth := by
  refine ⟨fun x => profile (shrink n • x),
    profile_smooth.comp (contDiff_id.const_smul (shrink n)),?_,2 / shrink n,?_⟩
  · intro x; rfl
  · intro x hx
    apply profile_zero
    have h := (div_lt_iff₀ (shrink_pos n)).mp hx
    have he : radius (shrink n • x) = shrink n * radius x := by
      simp only [radius,Prod.smul_fst,Prod.smul_snd,norm_smul,Real.norm_of_nonneg (shrink_pos n).le,
        mul_max_of_nonneg _ _ (shrink_pos n).le]
    rw [he,mul_comm]; exact h

theorem cutoff_action (i : Fin 2) (n : ℕ) (x : Pose) :
    action i (cutoff n) x =
      fderiv ℝ profile (shrink n • x) (shrink n • direction i x) := by
  let A := shrink n • ContinuousLinearMap.id ℝ Pose
  have h := (profile_smooth.differentiable (by simp) (A x)).hasFDerivAt.comp x A.hasFDerivAt
  change fderiv ℝ (profile ∘ A) x (direction i x) = _
  rw [h.fderiv]
  rfl

theorem cutoff_bound {C : ℝ} (hC : ∀ x : Pose, ‖x.2.2‖ ≤ π → ‖fderiv ℝ profile x‖ ≤ C)
    (i : Fin 2) (n : ℕ) (x : Pose) (hx : ‖x.2.2‖ ≤ π) :
    ‖action i (cutoff n) x‖ ≤ C * shrink n := by
  have hh : ‖(shrink n • x).2.2‖ ≤ π := by
    change ‖shrink n • x.2.2‖ ≤ π
    rw [norm_smul,Real.norm_of_nonneg (shrink_pos n).le]
    exact (mul_le_of_le_one_left (norm_nonneg _) (shrink_le n)).trans hx
  rw [cutoff_action]
  apply ((fderiv ℝ profile (shrink n • x)).le_opNorm _).trans
  rw [norm_smul,Real.norm_of_nonneg (shrink_pos n).le]
  exact mul_le_mul (hC _ hh) (mul_le_of_le_one_right (shrink_pos n).le (direction_bound i x))
    (mul_nonneg (shrink_pos n).le (norm_nonneg _)) ((norm_nonneg _).trans (hC _ hh))

end Vision
end BridgeSpectrum
