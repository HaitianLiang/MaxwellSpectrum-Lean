import DiffOptimal

/-! A bounded angular section on the actual state space and a continuous expression for every lifted horizontal derivative. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


open scoped ContDiff

theorem off_axis_bound (i : Fin n) (x : Torus n) {j : Fin n} (h : j ≠ i) :
    ‖representative i x j‖ ≤ 1 := by
  refine Quotient.inductionOn x fun y => ?_
  change ‖sectionRep i y j‖ ≤ 1
  simp only [sectionRep,Pi.sub_apply,embed,correction,label,if_neg h,mul_zero,sub_zero]
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
  linarith [Int.lt_floor_add_one (y j)]

theorem section_bound (hn : 3 ≤ n) (x : State n) : ‖(liftState hn x.val).1‖ ≤ (n:ℝ) := by
  let i := originIndex hn
  let y := representative i x.val.1
  have hy : ∑ k, y k = 0 := by
    change totalAngle (project y) = 0
    rw [show project y = x.val.1 from rep_spec _ _]
    exact x.property
  have ho : (∑ k ∈ Finset.univ.erase i, y k) = - y i := by
    rw [eq_neg_iff_add_eq_zero,sum_erase_add _ _ (mem_univ _),hy]
  change ‖y‖ ≤ (n:ℝ)
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  by_cases h : j = i
  · subst j
    rw [← norm_neg,← ho]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _k ∈ Finset.univ.erase i, (1:ℝ) :=
        sum_le_sum fun k hk => off_axis_bound i _ (mem_erase.mp hk).1
      _ ≤ n := by
        simp only [sum_const,nsmul_eq_mul,mul_one]
        exact_mod_cast (show (Finset.univ.erase i).card ≤ n by simp)
  exact (off_axis_bound i _ h).trans (by exact_mod_cast (show 1 ≤ n by omega))

def tangent (z : Cover n) : Dir n → Cover n
  | .inl i => (ray i,0)
  | .inr i => (0,field (0,axis i) z.1)

theorem tangent_cont (u : Dir n) : Continuous (fun z => tangent z u) := by
  cases u with
  | inl _ => exact continuous_const
  | inr _ => simp only [tangent]; unfold field; fun_prop

theorem run_line (z : Cover n) (u : Dir n) (s : ℝ) :
    runField z s u = z + s • tangent z u := by
  cases u <;> apply Prod.ext <;> simp [runField,tangent]

def liftedEntry (f : Full n → ℝ) (z : Cover n) : Slot n → ℝ
  | none => (f ∘ quotientPoint) z
  | some u => fderiv ℝ (f ∘ quotientPoint) z (tangent z u)

theorem entry_cont {f : Full n → ℝ} (hf : testClass f) (j : Slot n) :
    Continuous (fun z => liftedEntry f z j) := by
  cases j with
  | none => exact hf.1.continuous
  | some u => exact (hf.1.continuous_fderiv (by simp)).clm_apply (tangent_cont u)

theorem lifted_eq (hn : 3 ≤ n) {f : Full n → ℝ} (hf : testClass f) (j : Slot n) (x : State n) :
    component hn f x j = liftedEntry f (liftState hn x.val) j := by
  cases j with
  | none => simp [component,liftedEntry,liftState_spec]
  | some u =>
    let z := liftState hn x.val
    have h : HasDerivAt (fun s : ℝ => z + s • tangent z u) (tangent z u) 0 := by
      simpa using (((hasDerivAt_id' (0:ℝ)).smul_const (tangent z u)).const_add z)
    have hd := ((hf.1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 h).deriv
    simp only [component,curve,run_line,liftedEntry]
    simpa only [Function.comp_def,zero_smul,add_zero] using hd

end Roots
end MaxwellNetwork
