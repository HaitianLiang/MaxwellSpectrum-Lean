import Multigraph

/-! Low spectrum, all simultaneous relative errors and late-time comparison
for the concrete connected multigraph. There is no lower bound on the ratio
of the smallest to the largest positive graph level. -/
noncomputable section
open Filter
open scoped Topology
namespace BridgeSpectrum
namespace Graph
variable {n m : ℕ} {D H : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {ι : Type*} {l : Filter ι} {G : ι → Graph n m}
  {L : ι → D →L[ℝ] H} {δ b : ι → ℝ}

theorem moving_index {j : ι → ℕ}
    (hi : ∀ᶠ z in l, 1 ≤ j z ∧ j z < n)
    (C : ∀ᶠ z in l, Nonempty (Comparison (L z).toLinearMap (energy (L z))
      (G z).q (δ z) (b z)))
    (hd : Tendsto δ l (𝓝 0))
    (hb : Tendsto (fun z => b z * (G z).gamma n) l (𝓝 0)) :
    Tendsto (fun z => lowValue (L z) (j z)/(G z).gamma (j z+1)) l (𝓝 1) := by
  have hp : ∀ᶠ z in l, 0 < (G z).gamma (j z+1) :=
    hi.mono fun z hz => (G z).gamma_pos (by omega) hz.2
  have hs : Tendsto (fun z => b z * (G z).gamma (j z+1)) l (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    · filter_upwards [C,hp] with z hc h
      exact (mul_pos hc.some.b0 h).le
    · filter_upwards [C,hi] with z hc h
      exact mul_le_mul_of_nonneg_left ((G z).gamma_le h.2) hc.some.b0.le
  exact relative_limit (j := fun z => j z+1) C
    (hi.mono fun z h => ⟨_,(G z).trial h.2⟩) hp hd hs

variable [CompleteSpace D] [CompleteSpace H]

/-- One small-parameter event controls the entire positive slow spectrum,
the number of modes and the norm of the projection error. -/
theorem all_levels (hn : 2 ≤ n)
    (hq : ∀ z x, 0 ≤ energy (L z) x)
    (C : ∀ᶠ z in l, Nonempty (Comparison (L z).toLinearMap (energy (L z))
      (G z).q (δ z) (b z)))
    (hd : Tendsto δ l (𝓝 0))
    (hb : Tendsto (fun z => b z * (G z).gamma n) l (𝓝 0)) :
    ∀ ε > (0:ℝ), ∀ᶠ z in l,
      ∀ c : Comparison (L z).toLinearMap (energy (L z)) (G z).q (δ z) (b z),
        ∃ B : Band (L z) c.J n (δ z) (b z) ((G z).gamma n),
          ‖B.family.proj - sector c.J‖ < ε ∧ lowValue (L z) 0 = 0 ∧
          ∀ i : Fin n, 0 < i.val →
            0 < lowValue (L z) i.val ∧
            |lowValue (L z) i.val / (G z).gamma (i.val+1) - 1| < ε := by
  intro ε hε
  have hall : ∀ᶠ z in l, ∀ i : Fin n, 0 < i.val →
      0 < lowValue (L z) i.val ∧
      |lowValue (L z) i.val / (G z).gamma (i.val+1) - 1| < ε := by
    rw [eventually_all]
    intro i
    by_cases hi : 0 < i.val
    · have hh := moving_index (j := fun _ => i.val)
        (Eventually.of_forall fun _ => ⟨hi,i.isLt⟩) C hd hb
      filter_upwards [hh.eventually (lt_mem_nhds zero_lt_one),Metric.tendsto_nhds.mp hh ε hε]
        with z hpos he
      rw [Real.dist_eq] at he
      intro _
      have hγ := (G z).gamma_pos (by omega : 2 ≤ i.val+1) i.isLt
      exact ⟨by simpa using (lt_div_iff₀ hγ).mp hpos,he⟩
    · exact Eventually.of_forall fun _ h => (hi h).elim
  have hh := (hd.add (hb.const_mul 2).sqrt).const_mul 3
  simp only [mul_zero,Real.sqrt_zero,add_zero] at hh
  filter_upwards [hall,hh.eventually (gt_mem_nhds hε),hd.eventually
    (ge_mem_nhds (by norm_num : (0:ℝ)<1/8)), hb.eventually
    (ge_mem_nhds (by norm_num : (0:ℝ)<1/64))] with z hz he hd' hb'
  intro c
  have htrial := (G z).top_trial le_rfl
  obtain ⟨B⟩ := low_band c (hq z) hd' (by simp [Vertices]) htrial hb'
  have hzero := c.trial_up (by linarith) ((G z).zero_trial (by omega))
  rw [mul_zero] at hzero
  refine ⟨B,B.estimate.trans_lt (lt_of_le_of_lt ?_ he),
    le_antisymm (level_le hzero) (level_nonneg ⟨_,hzero⟩),hz⟩
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply add_le_add le_rfl
  apply Real.sqrt_le_sqrt
  rw [← mul_assoc, mul_comm (b z), mul_assoc]
  exact mul_le_mul_of_nonneg_right (gain_le_two c.d0 hd') (mul_nonneg c.b0.le htrial.1)

theorem heat_window {J : ι → Vertices n →ₗᵢ[ℝ] H} {t₀ : ι → ℝ}
    (hq : ∀ z x, 0 ≤ energy (L z) x)
    (C : ∀ᶠ z in l, ∃ c : Comparison (L z).toLinearMap (energy (L z))
      (G z).q (δ z) (b z), c.J = J z)
    (hd : Tendsto δ l (𝓝 0))
    (ht : ∀ᶠ z in l, 0 < t₀ z)
    (hb : Tendsto (fun z => b z / t₀ z) l (𝓝 0)) :
    ∀ ε > (0:ℝ), ∀ᶠ z in l, ∀ t : ℝ, t₀ z ≤ t → ∀ h : 0 < t,
      ‖(Form.graphNorm (L z) (hq z)).heat h - ((G z).lift (J z)).heat h‖ < ε := by
  apply uniform_heat (fun z => Form.graphNorm (L z) (hq z))
    (fun z => (G z).lift (J z)) δ b t₀ ht _ hd hb
  filter_upwards [C] with z hz
  obtain ⟨c,hc⟩ := hz
  rw [Form.graphNorm_q]
  exact ⟨c, fun u => (congrArg (fun j => j u) hc).symm⟩

end Graph
end BridgeSpectrum
