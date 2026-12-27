import RankHeat

/-! Uniform replacement of the graph rate by its sharp asymptotic value. -/
noncomputable section
open Filter
open scoped Topology RealInnerProductSpace
namespace BridgeSpectrum
namespace Pair

theorem exp_difference (x y : ℝ) :
    Real.exp (-x) - Real.exp (-y) ≤ (y-x)*Real.exp (-x) := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (x-y)) (Real.exp_pos (-x)).le
  rw [← Real.exp_add, show x-y + -x = -y by ring] at h
  linarith

theorem exp_damping {s r : ℝ} (hs : 0 ≤ s) (hr : 1/2 ≤ r) :
    s*Real.exp (-(s*r)) ≤ 2 := by
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  nlinarith [Real.add_one_le_exp (s*r)]

theorem uniform_exp {s r : ℝ} (hs : 0 ≤ s) (hr : 1/2 ≤ r) :
    |Real.exp (-(s*r)) - Real.exp (-s)| ≤ 2*|r-1| := by
  have h1 := exp_damping hs (by norm_num : (1:ℝ)/2 ≤ 1)
  rw [mul_one] at h1
  have h2 := exp_damping hs hr
  have hs' : 0 ≤ s*Real.exp (-s) := by positivity
  have hs'' : 0 ≤ s*Real.exp (-(s*r)) := by positivity
  apply abs_sub_le_iff.mpr
  constructor
  · apply (exp_difference (s*r) s).trans
    rw [show (s-s*r) * Real.exp (-(s*r)) = (s*Real.exp (-(s*r))) * (-(r-1)) by ring]
    exact (mul_le_mul_of_nonneg_left (neg_le_abs _) hs'').trans
      (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
  · apply (exp_difference s (s*r)).trans
    rw [show (s*r-s)*Real.exp (-s) = (s*Real.exp (-s)) * (r-1) by ring]
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) hs').trans
      (mul_le_mul_of_nonneg_right h1 (abs_nonneg _))

variable {D H : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace D] [CompleteSpace H]

theorem chain_error (p : Data) (J : Vertices 2 →ₗᵢ[ℝ] H)
    {s : ℝ} (hs : 0 < s) (hr : 1/2 ≤ p.graphRate/p.sharp) :
    ‖(chain J p.m p.n p.gate_pos).heat (div_pos hs p.sharp_pos) -
      (steady J p.m p.n + Real.exp (-s) • (sector J - steady J p.m p.n))‖ ≤
        2*|p.graphRate/p.sharp-1| := by
  have hh : sector J - steady J p.m p.n = lineProj (J (contrast p.m p.n)) :=
    sub_sub_cancel _ _
  rw [hh,chain_heat J p.m0 p.n0,add_sub_add_left_eq_sub,← sub_smul,
    norm_smul,Real.norm_eq_abs]
  apply (mul_le_of_le_one_right (abs_nonneg _) (lineProj_bound _)).trans
  rw [show s/p.sharp * rate p.m p.n p.gate = s*(p.graphRate/p.sharp) by
        unfold Data.graphRate; ring]
  exact uniform_exp hs.le hr


/-- The rank-two limit, in operator norm for every s ≥ s₀.
J is the sector embedding in mass-normalised coordinates. -/
theorem slow_limit {ι : Type*} {l : Filter ι} {p : ι → Data}
    {L : ι → D →L[ℝ] H} {δ b : ι → ℝ} (J : ι → Vertices 2 →ₗᵢ[ℝ] H)
    (hL : ∀ z x, 0 ≤ energy (L z) x)
    (hp : Tendsto (fun z => (p z).m/(p z).plus) l (𝓝 1))
    (hm : Tendsto (fun z => (p z).n/(p z).minus) l (𝓝 1))
    (hd : Tendsto δ l (𝓝 0))
    (hb : Tendsto (fun z => b z * (p z).sharp) l (𝓝 0))
    (hQ : ∀ᶠ z in l, ∃ Q : Local (L z) (p z).m (p z).n
      (p z).gate (δ z) (b z), Q.J = J z) {s₀ : ℝ} (h₀ : 0 < s₀) :
    ∀ ε > (0:ℝ), ∀ᶠ z in l, ∀ s : ℝ, s₀ ≤ s → ∀ hs : 0 < s,
      ‖(Form.graphNorm (L z) (hL z)).heat (div_pos hs (p z).sharp_pos) -
        (steady (J z) (p z).m (p z).n +
          Real.exp (-s) • (sector (J z) - steady (J z) (p z).m (p z).n))‖ < ε := by
  let F := fun z => Form.graphNorm (L z) (hL z)
  let G := fun z => chain (J z) (p z).m (p z).n (p z).gate_pos
  let t₀ := fun z => s₀/(p z).sharp
  have hC : ∀ᶠ z in l, ∃ C : Comparison (F z).L.toLinearMap (F z).q (G z).q (δ z) (b z),
      ∀ u, (G z).L u = C.J u := by
    filter_upwards [hQ] with z hz
    obtain ⟨Q,hJ⟩ := hz
    unfold F G
    rw [Form.graphNorm_q,chain_q]
    exact ⟨Q.comparison (p z).m0 (p z).n0,fun u => (congrArg (fun j => j u) hJ).symm⟩
  have ht : Tendsto (fun z => b z / t₀ z) l (𝓝 0) := by
    have h := hb.div_const s₀
    rw [zero_div] at h
    exact h.congr' (Eventually.of_forall fun z => (div_div_eq_mul_div _ _ _).symm)
  have hu := uniform_heat F G δ b t₀
    (Eventually.of_forall fun z => div_pos h₀ (p z).sharp_pos) hC hd ht
  have hg := graph_asymptotic hp hm
  have he := (hg.sub_const 1).abs.const_mul 2
  rw [sub_self,abs_zero,mul_zero] at he
  intro ε hε
  filter_upwards [hu (ε/2) (half_pos hε),hg.eventually (le_mem_nhds (by norm_num : (1:ℝ)/2 < 1)),
    he.eventually (gt_mem_nhds (half_pos hε))] with z hz hr he'
  intro s hs₀ hs
  have h := div_pos hs (p z).sharp_pos
  have ht' := hz _ (div_le_div_of_nonneg_right hs₀ (p z).sharp_pos.le) h
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((G z).heat h) _).trans_lt ?_
  have hh := add_lt_add ht' ((chain_error (p z) (J z) hs hr).trans_lt he')
  rw [add_halves] at hh
  exact hh

end Pair
end BridgeSpectrum
