import MassPlateau

/-! The periodic separator has bounded derivatives even before spatial truncation. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open scoped ContDiff

theorem unrestricted_cont {f : Full n → ℝ} (hf : ContDiff ℝ ∞ (f ∘ quotientPoint)) (j : Slot n) :
    Continuous (fun z => liftedEntry f z j) := by
  cases j with
  | none => exact hf.continuous
  | some u => exact (hf.continuous_fderiv (by simp)).clm_apply (tangent_cont u)

theorem unrestricted_eq (hn : 3 ≤ n) {f : Full n → ℝ} (hf : ContDiff ℝ ∞ (f ∘ quotientPoint)) (j : Slot n) (x : State n) :
    component hn f x j = liftedEntry f (liftState hn x.val) j := by
  cases j with
  | none => simp [component,liftedEntry,liftState_spec]
  | some u =>
    let z := liftState hn x.val
    have h : HasDerivAt (fun s : ℝ => z + s • tangent z u) (tangent z u) 0 := by
      simpa using (((hasDerivAt_id' (0:ℝ)).smul_const (tangent z u)).const_add z)
    have hd := ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 h).deriv
    simp only [component,curve,run_line,liftedEntry]
    simpa only [Function.comp_def,zero_smul,add_zero] using hd


variable (hn : 3 ≤ n) (ρ : ℝ) (i : Fin n)

theorem phase_entry (x : State n) (j : Slot n) :
    component hn (plateau ρ i) x j =
      liftedEntry (plateau ρ i) ((liftState hn x.val).1,0) j := by
  let x₀ : State n := ⟨(x.val.1,0),x.property⟩
  have e : component hn (plateau ρ i) x j = component hn (plateau ρ i) x₀ j := by
    cases j with
    | none => rfl
    | some u =>
      rw [component,component]
      congr 1
      funext s
      cases u <;> rfl
  exact e.trans (unrestricted_eq hn (plateau_smooth _ _) _ x₀)

theorem phase_entry_bound (j : Slot n) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : State n, ‖component hn (plateau ρ i) x j‖ ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : Cover n) (n:ℝ)).exists_bound_of_continuousOn
    (unrestricted_cont (plateau_smooth ρ i) j).continuousOn
  refine ⟨max C 1,lt_max_of_lt_right one_pos,fun x => ?_⟩
  rw [phase_entry]
  refine le_max_of_le_left (hC _ ?_)
  rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,norm_zero]
  exact max_le (section_bound hn x) (by positivity)

theorem phase_entry_meas (j : Slot n) :
    Measurable (fun x => component hn (plateau ρ i) x j) := by
  simp_rw [unrestricted_eq hn (plateau_smooth ρ i)]
  exact (unrestricted_cont (plateau_smooth _ _) j).measurable.comp
    ((liftState_meas hn).comp measurable_subtype_coe)

def truncated (a : ℝ) := plateau ρ i * cutoff a

theorem truncated_smooth {a : ℝ} (ha : 0 < a) : testClass (truncated ρ i a) := by
  obtain ⟨h,R,hr,hR⟩ := cutoff_smooth n ha
  refine ⟨(plateau_smooth ρ i).mul h,R,hr,fun x hx => ?_⟩
  rw [truncated,Pi.mul_apply,hR x hx,mul_zero]

theorem cutoff_identity (n : ℕ) : cutoff (n := n) 0 = 1 := by
  ext x
  rw [cutoff,zero_smul]
  exact (spatialBump n).eventuallyEq_one.self_of_nhds

theorem truncated_entry (x : State n) (a : ℝ) (u : Dir n) :
    component hn (truncated ρ i a) x (some u) =
      component hn (plateau ρ i) x (some u) * cutoff a x.val +
        plateau ρ i x.val * component hn (cutoff a) x (some u) := by
  have hd : DifferentiableAt ℝ (fun s => runField (liftState hn x.val) s u) 0 := by
    simp only [run_line]
    fun_prop
  have hf : DifferentiableAt ℝ (fun s => plateau ρ i (curve hn x u s)) 0 :=
    ((plateau_smooth ρ i).differentiable (by simp) _).comp 0 hd
  have hs : ContDiff ℝ ∞ (spatialBump n) := (spatialBump n).contDiff
  have hg : DifferentiableAt ℝ (fun s => cutoff a (curve hn x u s)) 0 :=
    ((hs.comp (show ContDiff ℝ ∞ (fun x : Cover n => a • x.2) from
      contDiff_const.smul contDiff_snd)).differentiable (by simp) _).comp 0 hd
  have he : curve hn x u 0 = x.val := by
    rw [curve,run_line,zero_smul,add_zero,liftState_spec]
  simpa only [component,he,truncated,Pi.mul_apply] using deriv_mul hf hg

end Roots
end MaxwellNetwork
