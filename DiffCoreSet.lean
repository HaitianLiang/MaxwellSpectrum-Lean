import DiffRecovery

/-! The defining smooth test set is linear, so estimates on individual test functions extend to the full graph relation. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


open scoped ContDiff

theorem curve_differentiable (hn : 3 ≤ n) {f : Full n → ℝ} (hf : testClass f)
    (x : State n) (u : Dir n) :
    DifferentiableAt ℝ (fun s => f (curve hn x u s)) 0 := by
  have h : DifferentiableAt ℝ (fun s => runField (liftState hn x.val) s u) 0 := by
    cases u <;> simp only [runField] <;> fun_prop
  exact (hf.1.differentiable (by simp) _).comp 0 h

theorem component_add (hn : 3 ≤ n) {f g : Full n → ℝ} (hf : testClass f)
    (hg : testClass g) (x : State n) (j : Slot n) :
    component hn (f+g) x j = component hn f x j + component hn g x j := by
  cases j with
  | none => rfl
  | some u => exact deriv_add (curve_differentiable hn hf x u) (curve_differentiable hn hg x u)

theorem component_smul (hn : 3 ≤ n) {f : Full n → ℝ} (hf : testClass f)
    (c : ℝ) (x : State n) (j : Slot n) :
    component hn (c • f) x j = c * component hn f x j := by
  cases j with
  | none => rfl
  | some u => exact deriv_const_mul c (curve_differentiable hn hf x u)

theorem zero_core (hn : 3 ≤ n) (T : ℝ) : 0 ∈ coreSet hn T := by
  refine ⟨fun _ => 0,⟨contDiff_const,1,one_pos,fun _ _ => rfl⟩,fun j => ?_⟩
  filter_upwards [Lp.coeFn_zero ℝ 2 (maxwellMeasure hn T)] with x hx
  change (0 : Physical hn T) x = _
  rw [hx]
  cases j <;> simp [component]

theorem add_core {hn : 3 ≤ n} {T : ℝ} {v w : Jet hn T} (hv : v ∈ coreSet hn T)
    (hw : w ∈ coreSet hn T) : v+w ∈ coreSet hn T := by
  obtain ⟨f,hf,hv⟩ := hv
  obtain ⟨g,hg,hw⟩ := hw
  refine ⟨f+g,?_,fun j => ?_⟩
  · obtain ⟨a,ha,h₁⟩ := hf.2
    obtain ⟨b,hb,h₂⟩ := hg.2
    refine ⟨hf.1.add hg.1,a+b,by positivity,fun z hz => ?_⟩
    simp [h₁ z (by linarith),h₂ z (by linarith)]
  filter_upwards [Lp.coeFn_add (v j) (w j),hv j,hw j] with x ha hb hc
  rw [PiLp.add_apply,ha,Pi.add_apply,hb,hc,component_add hn hf hg]

theorem smul_core {hn : 3 ≤ n} {T : ℝ} {v : Jet hn T} (hv : v ∈ coreSet hn T)
    (c : ℝ) : c • v ∈ coreSet hn T := by
  obtain ⟨f,hf,hv⟩ := hv
  refine ⟨c • f,?_,fun j => ?_⟩
  · obtain ⟨a,ha,h⟩ := hf.2
    refine ⟨contDiff_const.mul hf.1,a,ha,fun z hz => ?_⟩
    simp [h z hz]
  filter_upwards [Lp.coeFn_smul c (v j),hv j] with x ha hb
  rw [PiLp.smul_apply,ha,Pi.smul_apply,hb,smul_eq_mul,component_smul hn hf]

theorem jet_closure (hn : 3 ≤ n) (T : ℝ) :
    (jetGraph hn T : Set (Jet hn T)) = closure (coreSet hn T) := by
  have h : (Submodule.span ℝ (coreSet hn T) : Set (Jet hn T)) = coreSet hn T := by
    apply Set.Subset.antisymm _ Submodule.subset_span
    intro v hv
    exact Submodule.span_induction (p := fun x _ => x ∈ coreSet hn T) (fun _ h => h)
      (zero_core hn T) (fun _ _ _ _ h h' => add_core h h') (fun c _ _ h => smul_core h c) hv
  rw [← h]
  rfl

end Roots
end MaxwellNetwork
