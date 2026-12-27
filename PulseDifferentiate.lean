import PulseConcentration

/-! Differentiate spatial dilations under the true midpoint law. The dominating constant is produced from the smooth test. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


open Metric
open scoped ContDiff

def pulseRay (a : ℝ) (z : Cover n) : Cover n := (z.1,a • z.2)

def pulseVelocity (f : Full n → ℝ) (a : ℝ) (z : Cover n) :=
  fderiv ℝ (f ∘ quotientPoint) (pulseRay a z) (0,z.2)

theorem pulse_velocity_cont {f : Full n → ℝ} (hf : testClass f) :
    Continuous (Function.uncurry (pulseVelocity f)) := by
  have h := hf.1.continuous_fderiv (by simp)
  unfold Function.uncurry pulseVelocity pulseRay
  fun_prop

theorem pulse_velocity_bound (hn : 3 ≤ n) {f : Full n → ℝ} (hf : testClass f) :
    ∃ C : ℝ, ∀ z : State n, ∀ a ∈ ball (1:ℝ) (1/2),
      ‖pulseVelocity f a (liftState hn z.val)‖ ≤ C := by
  obtain ⟨R,hR,hfR⟩ := hf.2
  let L := max 2 (max (n:ℝ) (2*R))
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : ℝ × Cover n) L).exists_bound_of_continuousOn
    (pulse_velocity_cont hf).continuousOn
  refine ⟨max C 0,?_⟩
  intro x a ha
  rw [mem_ball,Real.dist_eq,abs_lt] at ha
  have hp : 1/2 < a := by linarith
  by_cases h : 2*R < ‖x.val.2‖
  · have hs : R < ‖(pulseRay a (liftState hn x.val)).2‖ := by
      change R < ‖a • x.val.2‖
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith)]
      nlinarith
    have he : f ∘ quotientPoint =ᶠ[𝓝 (pulseRay a (liftState hn x.val))] (fun _ => (0:ℝ)) := by
      filter_upwards [(continuous_snd.norm.tendsto _).eventually (lt_mem_nhds hs)] with w hw
      exact hfR _ (le_of_lt hw)
    rw [pulseVelocity,he.fderiv_eq,fderiv_const_apply,ContinuousLinearMap.zero_apply,norm_zero]
    exact le_max_right _ _
  apply le_max_of_le_left
  apply hC (a,liftState hn x.val)
  rw [mem_closedBall,dist_zero_right,Prod.norm_def,Prod.norm_def]
  exact max_le_max (by rw [Real.norm_eq_abs,abs_le]; constructor <;> linarith)
    (max_le_max (section_bound hn x) (not_lt.mp h))

def pulseDilated (hn : 3 ≤ n) (T : ℝ) (f : Full n → ℝ) (a : ℝ) :=
  ∫ z, f (shrinkPoint a z.val) ∂maxwellMeasure hn T

def pulseEuler (hn : 3 ≤ n) (T : ℝ) (f : Full n → ℝ) :=
  ∫ z, pulseVelocity f 1 (liftState hn z.val) ∂maxwellMeasure hn T

theorem pulse_ray_deriv (hn : 3 ≤ n) {f : Full n → ℝ} (hf : testClass f)
    (x : State n) (a : ℝ) :
    HasDerivAt (fun s => f (shrinkPoint s x.val)) (pulseVelocity f a (liftState hn x.val)) a := by
  let z := liftState hn x.val
  have hd : HasDerivAt (fun s => pulseRay s z) (0,z.2) a := by
    simpa only [one_smul] using
      (hasDerivAt_const a z.1).prodMk ((hasDerivAt_id' a).smul_const z.2)
  have he : (f ∘ quotientPoint) ∘ (fun s => pulseRay s z) =
      (fun s => f (shrinkPoint s x.val)) := by
    ext s
    change f (project (representative (originIndex hn) x.val.1),s • x.val.2) = _
    rw [rep_spec]
    rfl
  rw [← he]
  exact (hf.1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt a hd

theorem pulse_avg_deriv (hn : 3 ≤ n) {T : ℝ} (ht : 0 < T)
    {f : Full n → ℝ} (hf : testClass f) :
    HasDerivAt (pulseDilated hn T f) (pulseEuler hn T f) 1 := by
  haveI := maxwell_probability hn ht
  obtain ⟨C,hC⟩ := pulse_velocity_bound hn hf
  let F (a : ℝ) (x : State n) := f (shrinkPoint a x.val)
  let G (a : ℝ) (x : State n) := pulseVelocity f a (liftState hn x.val)
  have hm (a : ℝ) : Measurable (F a) :=
    (full_test_meas hn hf).comp ((pulse_shrink_meas _).comp measurable_subtype_coe)
  have hg : Measurable (G 1) := (pulse_velocity_cont hf).measurable.comp
    (measurable_const.prodMk ((liftState_meas hn).comp measurable_subtype_coe))
  have hi : Integrable (F 1) (maxwellMeasure hn T) := by
    have hh : Integrable (fun x : State n => f x.val) (maxwellMeasure hn T) :=
      (entry_mem hn ht hf none).integrable (by norm_num)
    simpa only [F,shrinkPoint,one_smul,Prod.mk.eta] using hh
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := maxwellMeasure hn T)
    (F := F) (F' := G) (x₀ := 1) (by norm_num : (0:ℝ)<1/2)
    (Eventually.of_forall fun a => (hm a).aestronglyMeasurable) hi hg.aestronglyMeasurable
    (ae_of_all _ hC) (integrable_const C) (ae_of_all _ fun x a _ => pulse_ray_deriv hn hf x a)).2

end Roots
end MaxwellNetwork
