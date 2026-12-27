import DiffRate
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Smooth spatial cutoffs with explicit horizontal Jacobian and a common pointwise bound. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


open scoped ContDiff

def spatialBump (n : ℕ) : ContDiffBump (0 : Space n) := ⟨1,2,by norm_num,by norm_num⟩

def cutoff (a : ℝ) (x : Full n) := spatialBump n (a • x.2)

theorem cutoff_smooth (n : ℕ) {a : ℝ} (ha : 0 < a) : testClass (cutoff (n := n) a) := by
  have hd : ContDiff ℝ ∞ (spatialBump n) := (spatialBump n).contDiff
  refine ⟨hd.comp (show ContDiff ℝ ∞ (fun z : Cover n => a • z.2) from contDiff_const.smul contDiff_snd),
    2/a,by positivity,fun z hz => ?_⟩
  apply (spatialBump n).zero_of_le_dist
  rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos ha,mul_comm]
  exact (div_le_iff₀ ha).mp hz

theorem field_bound (i : Fin n) (y : Coord n) : ‖field (0,axis i) y‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro j
  by_cases hj : j = i
  · simp only [field,axis,if_pos hj,one_mul,Prod.norm_def,Real.norm_eq_abs]
    exact max_le (abs_cos_le_one _) (abs_sin_le_one _)
  simp [field,axis,hj]

def velocity (hn : 3 ≤ n) (x : State n) : Dir n → Space n
  | .inl _ => 0
  | .inr i => field (0,axis i) (liftState hn x.val).1

theorem velocity_bound (hn : 3 ≤ n) (x : State n) (u : Dir n) : ‖velocity hn x u‖ ≤ 1 := by
  cases u with
  | inl i => simp [velocity]
  | inr i => exact field_bound _ _

theorem velocity_meas (hn : 3 ≤ n) (u : Dir n) :
    Measurable (fun x => velocity hn x u) := by
  cases u with
  | inl i => exact measurable_const
  | inr i =>
    have h : Continuous (fun y : Coord n => field (0,axis i) y) := by
      unfold field
      fun_prop
    exact h.measurable.comp ((liftState_meas hn).fst.comp measurable_subtype_coe)

theorem cutoff_diff (hn : 3 ≤ n) (x : State n) (a : ℝ) (u : Dir n) :
    component hn (cutoff a) x (some u) =
      fderiv ℝ (spatialBump n) (a • x.val.2) (a • velocity hn x u) := by
  have he : (fun s => cutoff a (curve hn x u s)) = (spatialBump n) ∘
      (fun s : ℝ => a • x.val.2 + s • (a • velocity hn x u)) := by
    funext s
    cases u with
    | inl i => simp only [Function.comp_apply,velocity,smul_zero,add_zero]; rfl
    | inr i =>
      change spatialBump n (a • (x.val.2 + s • velocity hn x (.inr i))) = _
      rw [smul_add,smul_comm a s]
      rfl
  have hd : ContDiff ℝ ∞ (spatialBump n) := (spatialBump n).contDiff
  have h : HasDerivAt (fun s : ℝ => a • x.val.2 + s • (a • velocity hn x u))
      (a • velocity hn x u) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const (a • velocity hn x u)).const_add (a • x.val.2))
  rw [component,he]
  simpa only [zero_smul,add_zero] using
    ((hd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 h).deriv

theorem cutoff_bound (hn : 3 ≤ n) :
    ∃ C : ℝ, ∀ a : ℝ, |a| ≤ 1 → ∀ x : State n, ∀ j : Slot n,
      ‖component hn (cutoff a) x j‖ ≤ C := by
  have hd : ContDiff ℝ ∞ (spatialBump n) := (spatialBump n).contDiff
  obtain ⟨C,hC⟩ := ((spatialBump n).hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (hd.continuous_fderiv (by simp))
  refine ⟨max 1 C,fun a ha x j => ?_⟩
  cases j with
  | none =>
    apply le_max_of_le_left
    rw [component,cutoff,Real.norm_eq_abs,abs_of_nonneg (spatialBump n).nonneg]
    exact (spatialBump n).le_one
  | some u =>
    rw [cutoff_diff]
    have hw : ‖a • velocity hn x u‖ ≤ 1 := by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_one₀ ha (norm_nonneg _) (velocity_bound _ _ _)
    apply le_max_of_le_right
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hw).trans (hC _))

end Roots
end MaxwellNetwork
