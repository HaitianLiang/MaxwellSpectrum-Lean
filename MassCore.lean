import MassDerivative

/-! Graph approximation of the angular trial by spatially compact smooth functions. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


variable (hn : 3 ≤ n) (ρ : ℝ) (i : Fin n)

theorem truncated_cont (x : State n) (j : Slot n) :
    Continuous (fun a => component hn (truncated ρ i a) x j) := by
  have hc : Continuous (fun a => cutoff a x.val) := cutoff_cont hn x none
  cases j with
  | none => exact continuous_const.mul hc
  | some u =>
    simp only [truncated_entry]
    exact (continuous_const.mul hc).add (continuous_const.mul (cutoff_cont hn x (some u)))

theorem truncated_bound (j : Slot n) : ∃ C : ℝ, ∀ a : ℝ, |a| ≤ 1 →
    ∀ x : State n, ‖component hn (truncated ρ i a) x j‖ ≤ C := by
  obtain ⟨D,hD⟩ := cutoff_bound hn
  obtain ⟨B,hB,hb⟩ := phase_entry_bound hn ρ i j
  have hp (x : State n) : ‖plateau ρ i x.val‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (plateau_range _ _ _).1]
    exact (plateau_range _ _ _).2
  cases j with
  | none =>
    refine ⟨D,fun a ha x => ?_⟩
    change ‖plateau ρ i x.val * cutoff a x.val‖ ≤ _
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hp x)).trans (hD a ha x none)
  | some u =>
    refine ⟨B*D+D,fun a ha x => ?_⟩
    rw [truncated_entry]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact mul_le_mul (hb x) (hD a ha x none) (norm_nonneg _) hB.le
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hp x)).trans (hD a ha x (some u))

theorem plateau_graph {T : ℝ} (ht : 0 < T) :
    ∃ v ∈ jetGraph hn T, ∀ j, ⇑(v j) =ᵐ[maxwellMeasure hn T]
      (fun x => component hn (plateau ρ i) x j) := by
  haveI := maxwell_probability hn ht
  let a := fun k : ℕ => 1 / ((k : ℝ)+1)
  have ha (k : ℕ) : 0 < a k := by unfold a; positivity
  have ha' (k : ℕ) : |a k| ≤ 1 := by
    rw [abs_of_pos (ha k)]
    exact div_le_self (by norm_num) (by simp)
  have hh (k : ℕ) := core_representative hn ht (truncated_smooth ρ i (ha k))
  choose u hu using hh
  have hg (k) : u k ∈ coreSet hn T := ⟨_,truncated_smooth ρ i (ha k),hu k⟩
  let f := fun (a : ℝ) (j : Slot n) (x : State n) => component hn (truncated ρ i a) x j
  have h₀ : truncated ρ i 0 = plateau ρ i := by rw [truncated,cutoff_identity,mul_one]
  have hm (j) : Measurable (f 0 j) := by
    simpa only [f,h₀] using phase_entry_meas hn ρ i j
  have hf (j) : MemLp (f 0 j) 2 (maxwellMeasure hn T) := by
    obtain ⟨C,hC⟩ := truncated_bound hn ρ i j
    exact MemLp.of_bound (hm j).aestronglyMeasurable C (ae_of_all _ (hC 0 (by norm_num)))
  let v : Jet hn T := (WithLp.equiv 2 _).symm fun j => (hf j).toLp (f 0 j)
  have hv (j) : ⇑(v j) =ᵐ[maxwellMeasure hn T] f 0 j := (hf j).coeFn_toLp
  have h (j : Slot n) : Tendsto (fun k => u k j) atTop (𝓝 (v j)) := by
    obtain ⟨C,hC⟩ := truncated_bound hn ρ i j
    exact bounded_two _ _ (fun k => f (a k) j) (f 0 j) (fun k => hu k j) (hv j)
      (fun k => entry_meas hn (truncated_smooth ρ i (ha k)) j) (hm j) C
      (fun k => hC _ (ha' k)) (hC 0 (by norm_num))
      (fun x => ((truncated_cont hn ρ i x j).tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat)
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Slot n => Physical hn T)
  have hd : Tendsto (fun k => e (u k)) atTop (𝓝 (e v)) := tendsto_pi_nhds.mpr h
  have hlim : Tendsto u atTop (𝓝 v) := (e.symm.continuous.tendsto (e v)).comp hd
  exact ⟨v,mem_closure_of_tendsto hlim (Eventually.of_forall fun k => Submodule.subset_span (hg k)),
    by simpa only [f,h₀] using hv⟩

end Roots
end MaxwellNetwork
