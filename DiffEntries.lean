import DiffSection

/-! All spatially compact smooth quotient functions have measurable, bounded horizontal components and define members of the test graph. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


open Metric

theorem entry_meas (hn : 3 ≤ n) {f : Full n → ℝ} (hf : testClass f) (j : Slot n) :
    Measurable (fun x => component hn f x j) := by
  simp_rw [lifted_eq hn hf]
  exact (entry_cont hf j).measurable.comp ((liftState_meas hn).comp measurable_subtype_coe)

theorem entry_outside {f : Full n → ℝ} {R : ℝ} (hr : ∀ x : Full n, R ≤ ‖x.2‖ → f x = 0)
    (z : Cover n) (hz : R < ‖z.2‖) (j : Slot n) : liftedEntry f z j = 0 := by
  have he : f ∘ quotientPoint =ᶠ[𝓝 z] (fun _ => (0:ℝ)) := by
    filter_upwards [(continuous_snd.norm.tendsto z).eventually (lt_mem_nhds hz)] with w hw
    exact hr _ (le_of_lt hw)
  cases j with
  | none => exact he.self_of_nhds
  | some u => rw [liftedEntry,he.fderiv_eq,fderiv_const_apply,ContinuousLinearMap.zero_apply]

theorem entry_bound (hn : 3 ≤ n) {f : Full n → ℝ} (hf : testClass f) (j : Slot n) :
    ∃ C : ℝ, ∀ x : State n, ‖component hn f x j‖ ≤ C := by
  obtain ⟨R,hR,hfR⟩ := hf.2
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : Cover n) (max (n:ℝ) R)).exists_bound_of_continuousOn
    (entry_cont hf j).continuousOn
  refine ⟨max C 0,fun x => ?_⟩
  rw [lifted_eq hn hf]
  by_cases h : R < ‖x.val.2‖
  · rw [entry_outside hfR _ h,norm_zero]
    exact le_max_right _ _
  apply le_max_of_le_left
  apply hC
  rw [mem_closedBall,dist_zero_right,Prod.norm_def]
  exact max_le_max (section_bound hn x) (le_of_not_gt h)

theorem entry_mem (hn : 3 ≤ n) {T : ℝ} (ht : 0 < T) {f : Full n → ℝ} (hf : testClass f)
    (j : Slot n) : MemLp (fun x => component hn f x j) 2 (maxwellMeasure hn T) := by
  haveI := maxwell_probability hn ht
  obtain ⟨C,hC⟩ := entry_bound hn hf j
  exact MemLp.of_bound (entry_meas hn hf j).aestronglyMeasurable C (ae_of_all _ hC)

theorem core_representative (hn : 3 ≤ n) {T : ℝ} (ht : 0 < T)
    {f : Full n → ℝ} (hf : testClass f) :
    ∃ v : Jet hn T, ∀ j, ∀ᵐ x ∂maxwellMeasure hn T, v j x = component hn f x j :=
  ⟨(WithLp.equiv 2 _).symm (fun j => (entry_mem hn ht hf j).toLp _),
    fun j => (entry_mem hn ht hf j).coeFn_toLp⟩

end Roots
end MaxwellNetwork
