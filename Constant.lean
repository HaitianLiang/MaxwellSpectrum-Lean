import Bumps
/-! The constant function belongs to the actual closed test domain and has
zero gradient. No rate of decay of the finite measure is required. -/
noncomputable section
open Filter MeasureTheory Real
open scoped Topology
namespace BridgeSpectrum
namespace Vision
open Pair
variable {μ : Measure Pose} [IsFiniteMeasure μ] {h : chart μ}

theorem l2_dominated (F : ℕ → Lp ℝ 2 μ) (y : Lp ℝ 2 μ)
    (g : ℕ → Pose → ℝ) (hc : ∀ n, Continuous (g n))
    (he : ∀ n, (↑(F n - y) : Pose → ℝ) =ᵐ[μ] g n)
    (C : ℝ) (hb : ∀ n, ∀ᵐ x ∂μ, ‖g n x‖ ≤ C)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => g n x) atTop (𝓝 0)) :
    Tendsto F atTop (𝓝 y) := by
  have hl : Tendsto (fun n => ∫ x, (g n x)^2 ∂μ) atTop (𝓝 (∫ _ : Pose, (0:ℝ) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => C^2)
    · exact fun n => ((hc n).pow 2).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      filter_upwards [hb n] with x hx
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hx _
    · filter_upwards [ht] with x hx
      simpa using hx.pow 2
  rw [integral_zero] at hl
  have hq : Tendsto (fun n => ‖F n-y‖^2) atTop (𝓝 0) := by
    apply hl.congr'
    exact Eventually.of_forall fun n => by
      dsimp only
      rw [l2_square]
      exact integral_congr_ae ((he n).symm.mono fun x hx => congrArg (fun a : ℝ => a^2) hx)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hq.sqrt

theorem values_converge (h : chart μ) :
    Tendsto (fun n => value h (cutoff n)) atTop (𝓝 (ind μ MeasurableSet.univ)) := by
  apply l2_dominated _ _ (fun n x => profile (shrink n • x) - 1) _ _ 1
  · intro n
    exact Eventually.of_forall fun x => by
      have hp := profile_unit (shrink n • x)
      rw [Real.norm_eq_abs,abs_le]; constructor <;> linarith
  · exact Eventually.of_forall fun x => by
      have hh := (profile_smooth.continuous.tendsto _).comp (shrink_limit.smul_const x)
      rw [zero_smul,profile_at_zero] at hh
      simpa [Function.comp_def] using hh.sub_const 1
  · intro n
    exact (profile_smooth.continuous.comp (continuous_const.smul continuous_id)).sub continuous_const
  · intro n
    have hv : (value h (cutoff n) : Pose → ℝ) =ᵐ[μ] (cutoff n).val :=
      (mem_value h _).coeFn_toLp
    have he : (ind μ MeasurableSet.univ : Pose → ℝ) =ᵐ[μ] fun _ => (1:ℝ) := by
      simpa [ind] using (indicatorConstLp_coeFn (μ := μ) (p := 2)
        (hs := MeasurableSet.univ) (hμs := measure_ne_top μ _) (c := (1:ℝ)))
    exact (Lp.coeFn_sub _ _).trans (hv.sub he)

theorem gradients_converge (h : chart μ) (i : Fin 2) :
    Tendsto (fun n => field h i (cutoff n)) atTop (𝓝 0) := by
  obtain ⟨C,hC,hb⟩ := profile_gradient
  apply l2_dominated _ _ (fun n => action i (cutoff n)) _ _ C
  · intro n
    filter_upwards [h] with x hx
    exact (cutoff_bound hb i n x hx).trans (mul_le_of_le_one_right hC (shrink_le n))
  · filter_upwards [h] with x hx
    have hc := shrink_limit.const_mul C
    rw [mul_zero] at hc
    exact squeeze_zero_norm (fun n => cutoff_bound hb i n x hx) hc
  · intro n
    exact ((cutoff n).property.1.continuous_fderiv (by simp)).clm_apply (direction_continuous i)
  · intro n
    rw [sub_zero]
    exact (mem_action h i _).coeFn_toLp

theorem constant_in_domain (R : Regular h) :
    ∃ e : (closedFrame R).domain, (closedFrame R).evaluation e = ind μ MeasurableSet.univ ∧
      ∀ i, (closedFrame R).derivative i e = 0 := by
  let A := closedFrame R
  let v : Core.Ambient (Lp ℝ 2 μ) 2 := (WithLp.equiv 2 (Fin 3 → Lp ℝ 2 μ)).symm
    (Fin.cons (α := fun _ => Lp ℝ 2 μ) (ind μ MeasurableSet.univ) (fun _ => 0))
  have hc : Tendsto (fun n => A.jet (cutoff n)) atTop (𝓝 v) := by
    change Tendsto (fun n => (fun j => A.jet (cutoff n) j)) atTop (𝓝 (fun j => v j))
    rw [tendsto_pi_nhds]
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [Core.jet,v,A,closedFrame] using values_converge h
    · simpa [Core.jet,v,A,closedFrame] using gradients_converge h j
  have hm : v ∈ A.domain := mem_closure_of_tendsto hc
    (Eventually.of_forall fun n => ⟨cutoff n,rfl⟩)
  refine ⟨⟨v,hm⟩,?_,?_⟩
  · change v 0 = _
    simp [v]
  · intro i
    change v i.succ = _
    simp [v]

end Vision
end BridgeSpectrum
