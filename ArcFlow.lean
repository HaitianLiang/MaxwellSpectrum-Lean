import ArcLimit

/-! Horizontal flow preserves the state constraint. Compact support supplies uniform bounds for weighted translates. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


variable {f : Full n → ℝ}

theorem arc_state (hn : 3 ≤ n) (u : Dir n) (s : ℝ) (x : State n) :
    totalAngle (arcFlow hn s u x.val).1 = 0 := by
  have h : totalAngle (quotientPoint (liftState hn x.val)).1 = 0 := by rw [liftState_spec];exact x.property
  cases u with
  | inl i =>
    change (∑ k, ((liftState hn x.val).1+s • ray i) k) = 0
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← mul_sum,ray_sum,mul_zero,add_zero]
    exact h
  | inr i => exact h

theorem arc_flow_deriv (hn : 3 ≤ n) (hf : testClass f) (u : Dir n) (z : Full n) (s : ℝ) :
    HasDerivAt (fun r => f (arcFlow hn r u z)) (arcD hn u f (arcFlow hn s u z)) s := by
  let x := liftState hn z
  have he : tangent (runField x s u) u = tangent x u := by cases u <;> rfl
  have hd : HasDerivAt (fun r => runField x r u) (tangent x u) s := by
    simp only [run_line]
    simpa using (((hasDerivAt_id' s).smul_const (tangent x u)).const_add x)
  change HasDerivAt _ (arcD hn u f (quotientPoint (runField x s u))) _
  rw [arc_D_lift hn hf,he]
  exact (hf.1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s hd

theorem arc_translated (hn : 3 ≤ n) (hf : testClass f) (u : Dir n) :
    ArcLimit (fun s z => f (arcFlow hn s u z)) f := by
  obtain ⟨C,hC⟩ := entry_bound hn hf none
  refine ⟨fun s => (full_test_meas hn hf).comp (arc_flow_meas hn s u),
    ⟨C,fun s _ z => hC ⟨_,arc_state hn u s z⟩⟩,fun z => ?_⟩
  have hh := (arc_flow_deriv hn hf u z 0).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
  simpa only [arc_flow_zero] using hh

theorem arc_weighted (hn : 3 ≤ n) (hf : testClass f) (u : Dir n) :
    ArcLimit (fun s z => pulseSize z.2*f (arcFlow hn s u z)) (fun z => pulseSize z.2*f z) := by
  have h := arc_translated hn hf u
  refine ⟨fun s => full_test_meas hn (arc_size_test (arc_flow_test hn hf s u)),?_,
    fun z => (h.limit z).const_mul _⟩
  obtain ⟨C,hC⟩ := h.bound
  obtain ⟨R,hr,hR⟩ := hf.2
  have hc : Continuous (pulseSize (n := n)) := by unfold pulseSize spatialSq pointSq;fun_prop
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : Space n) (R+1)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 0 B*max 0 C,fun s hs z => ?_⟩
  by_cases hz : ‖z.val.2‖ ≤ R+1
  · rw [norm_mul]
    exact mul_le_mul ((hB _ (by rwa [Metric.mem_closedBall,dist_zero_right])).trans (le_max_right _ _))
      ((hC s hs z).trans (le_max_right _ _)) (norm_nonneg _) (le_max_left _ _)
  have hq : R ≤ ‖(arcFlow hn s u z.val).2‖ := by
    cases u with
    | inl i => exact show R ≤ ‖z.val.2‖ by linarith
    | inr i =>
      let v := field (0,axis i) (liftState hn z.val).1
      have hv : ‖s • v‖ ≤ 1 := by
        rw [norm_smul,Real.norm_eq_abs]
        exact mul_le_one₀ hs (norm_nonneg _) (field_bound _ _)
      change R ≤ ‖z.val.2+s • v‖
      have hh := norm_sub_le (z.val.2+s • v) (s • v)
      rw [add_sub_cancel_right] at hh; linarith
  simp only [hR _ hq,mul_zero,norm_zero]
  exact mul_nonneg (le_max_left _ _) (le_max_left _ _)

end Roots
end MaxwellNetwork
