import Cutoff

/-! A moving relative gap in the finite problem yields operator-norm
convergence at the corresponding cut in the ambient space. -/
noncomputable section
open Filter
open scoped Topology RealInnerProductSpace
namespace BridgeSpectrum
variable {D H K : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  [CompleteSpace D] [CompleteSpace H] [FiniteDimensional ℝ K]

/-- The parameter t is the reciprocal cutoff. The comparison is uniform
over all graph slices of the specified dimension and separation. -/
theorem cluster_limit {ι : Type*} {l : Filter ι} {n : ℕ}
    (L : ι → D →L[ℝ] H) (G : ι → Form K H) (d b t : ι → ℝ)
    (hL : ∀ z x, 0 ≤ energy (L z) x)
    (ht : ∀ᶠ z in l, 0 < t z)
    (C : ∀ᶠ z in l, ∃ c : Comparison (L z).toLinearMap (energy (L z))
      (G z).q (d z) (b z), ∀ u, (G z).L u = c.J u)
    (hd : Tendsto d l (𝓝 0)) (hb : Tendsto (fun z => b z/t z) l (𝓝 0))
    {a c : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (hc : 1 < c) :
    ∀ ε > (0:ℝ), ∀ᶠ z in l, ∀ S : Slice (G z) n (t z) a c,
      ∃ U : Slice (Form.graphNorm (L z) (hL z)) n (t z) ((1+a)/2) 1,
        ‖U.proj-S.proj‖ < ε := by
  intro ε hε
  let w := fun z => d z + Real.sqrt (b z/t z)
  have hw : Tendsto w l (𝓝 0) := by simpa [w] using hd.add hb.sqrt
  have hg : Tendsto (fun z => gain (d z)*a) l (𝓝 a) := by
    have hh : ContinuousAt gain 0 := by unfold gain; fun_prop (disch := norm_num)
    simpa [gain,Function.comp_def] using (hh.tendsto.comp hd).mul_const a
  have hr : Tendsto (fun z => 1/retain (w z)) l (𝓝 1) := by
    have hh : ContinuousAt (fun x => 1/retain x) 0 := by
      unfold retain
      fun_prop (disch := norm_num)
    simpa [retain,Function.comp_def] using hh.tendsto.comp hw
  let M := (n:ℝ) * (4/(1-(1+a)/2)) + n * (4/(1-a))
  have hR : Tendsto (fun z => M * boundR (d z) (b z/t z)) l (𝓝 0) := by
    have hh := continuous_boundR.continuousAt.tendsto.comp (hd.prodMk_nhds hb)
    simpa [Function.comp_def,boundR_zero] using hh.const_mul M
  filter_upwards [C,ht,hw.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/8)),
    hg.eventually (ge_mem_nhds (by linarith : a < (1+a)/2)),
    hr.eventually (gt_mem_nhds hc),hR.eventually (gt_mem_nhds hε)] with z hz htz hm hg' hr' he
  obtain ⟨Q,hJ⟩ := hz
  intro S
  have hsq : b z/t z ≤ w z^2 := calc
    _ = Real.sqrt (b z/t z)^2 := (Real.sq_sqrt (div_pos Q.b0 htz).le).symm
    _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_add_of_nonneg_left Q.d0) _
  obtain ⟨U,hU⟩ := separated_cutoff Q (hL z) hJ S htz ha ha' hc
    (le_add_of_nonneg_right (Real.sqrt_nonneg _)) hm hsq hg' hr'
  exact ⟨U,hU.trans_lt he⟩

end BridgeSpectrum
