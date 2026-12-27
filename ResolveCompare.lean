import Resolvent
/-! Quantitative norm-resolvent comparison directly from the two variational
tests. This proof does not need any gaps between the graph eigenvalues. -/
noncomputable section
open Filter
open scoped Topology
namespace BridgeSpectrum

def penalty (d e : ℝ) := 2*e + e^2 + d
def boundR (d a : ℝ) := d + Real.sqrt (2 * penalty d (d + Real.sqrt a))

theorem continuous_boundR : Continuous (fun p : ℝ × ℝ => boundR p.1 p.2) := by
  unfold boundR penalty
  fun_prop

theorem boundR_zero : boundR 0 0 = 0 := by simp [boundR,penalty]

variable {D H K : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  [CompleteSpace D] [CompleteSpace H] [CompleteSpace K]
  {A : Form D H} {G : Form K H} {δ b s : ℝ}

omit [CompleteSpace K] in
theorem cost_transfer (hs : 0 < s) (z : H) (y : K) {ε : ℝ}
    (hd : 0 ≤ δ)
    (hl : ‖G.L y - A.R hs z‖ ≤ ε*‖z‖)
    (hg : G.q y ≤ (1+δ)*A.q (A.solve hs z)) :
    G.cost s z y ≤ A.cost s z (A.solve hs z) + penalty δ ε * ‖z‖^2 := by
  have hb := A.apriori hs z
  have ht : ‖G.L y-z‖ ≤ ‖A.R hs z-z‖ + ε*‖z‖ := by
    have h := norm_add_le (G.L y - A.R hs z) (A.R hs z-z)
    rw [sub_add_sub_cancel] at h
    linarith
  have hsq := pow_le_pow_left₀ (norm_nonneg _) ht 2
  have hn := (norm_nonneg _).trans hl
  have hp := mul_le_mul_of_nonneg_right hb.1 hn
  have he := mul_le_mul_of_nonneg_left hg hs.le
  have hδ := mul_le_mul_of_nonneg_left hb.2 hd
  change ‖G.L y-z‖^2 + s*G.q y ≤
    (‖A.R hs z-z‖^2 + s*A.q (A.solve hs z)) + (2*ε+ε^2+δ)*‖z‖^2
  linarith

theorem norm_resolvent (C : Comparison A.L.toLinearMap A.q G.q δ b)
    (hJ : ∀ u, G.L u = C.J u) (hs : 0 < s) :
    ‖A.R hs - G.R hs‖ ≤ boundR δ (b / s) := by
  let ε := δ + Real.sqrt (b/s)
  have he : δ ≤ ε := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  apply ContinuousLinearMap.opNorm_le_bound _ (add_nonneg C.d0 (Real.sqrt_nonneg _))
  intro z
  let x := A.solve hs z
  let u := G.solve hs z
  have hz : Real.sqrt (b * A.q x) ≤ Real.sqrt (b/s)*‖z‖ := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    have hb := C.b0
    rw [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ b/s),div_mul_eq_mul_div]
    apply (le_div_iff₀ hs).mpr
    have h : s*A.q x ≤ ‖z‖^2 := (A.apriori hs z).2
    linarith [mul_le_mul_of_nonneg_left h hb.le]
  have hd : ‖G.L (C.P x) - A.R hs z‖ ≤ ε*‖z‖ := by
    rw [hJ,norm_sub_rev]
    apply (C.approx x).trans
    change δ*‖A.R hs z‖ + Real.sqrt (b*A.q x) ≤ _
    unfold ε
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (A.contract hs _) C.d0) hz
  have hu : ‖A.L (C.I u) - G.R hs z‖ ≤ δ*‖z‖ := by
    have ht : ‖u‖ ≤ ‖z‖ := by
      rw [← C.J.norm_map u,← hJ]
      exact G.contract hs z
    change ‖A.L (C.I u) - G.L u‖ ≤ _
    rw [hJ]
    exact (C.recover u).trans (mul_le_mul_of_nonneg_left ht C.d0)
  have hp := cost_transfer hs z (C.P x) C.d0 hd (C.down x)
  have hq := cost_transfer hs z (C.I u) C.d0
    (hu.trans (mul_le_mul_of_nonneg_right he (norm_nonneg z))) (C.up u)
  have h1 := A.minimizer hs z (C.I u)
  have h2 := G.minimizer hs z (C.P x)
  have h3 : ‖A.L (C.I u) - A.R hs z‖^2 ≤ (2*penalty δ ε)*‖z‖^2 := by
    linarith only [h1,h2,hp,hq,sq_nonneg ‖G.L (C.P x)-G.R hs z‖]
  have h4 : ‖A.L (C.I u) - A.R hs z‖ ≤ Real.sqrt (2 * penalty δ ε)*‖z‖ := by
    have : 0 ≤ penalty δ ε := by
      have hδ := C.d0
      have hε := hδ.trans he
      unfold penalty
      positivity
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ Real.sqrt (2 * penalty δ ε)*‖z‖)).mp
    rw [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ 2*penalty δ ε)]
    exact h3
  change ‖A.R hs z-G.R hs z‖ ≤ (δ + Real.sqrt (2 * penalty δ ε))*‖z‖
  have hh := norm_sub_le (A.L (C.I u)-G.R hs z) (A.L (C.I u)-A.R hs z)
  rw [sub_sub_sub_cancel_left] at hh
  rw [add_mul]
  exact hh.trans (add_le_add hu h4)

/-- Arbitrary moving times in the late-time regime. -/
theorem resolvent_limit {ι : Type*} {l : Filter ι}
    (F : ι → Form D H) (Q : ι → Form K H) (d a t : ι → ℝ)
    (ht : ∀ z, 0 < t z)
    (C : ∀ᶠ z in l, ∃ c : Comparison (F z).L.toLinearMap (F z).q (Q z).q (d z) (a z),
                          ∀ u, (Q z).L u = c.J u)
    (hd : Tendsto d l (𝓝 0)) (hb : Tendsto (fun z => a z / t z) l (𝓝 0)) :
    Tendsto (fun z => ‖(F z).R (ht z) - (Q z).R (ht z)‖) l (𝓝 0) := by
  have hu : Tendsto (fun z => boundR (d z) (a z / t z)) l (𝓝 0) := by
    have hh := continuous_boundR.continuousAt.tendsto.comp (hd.prodMk_nhds hb)
    simpa [Function.comp_def,boundR_zero] using hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [C] with z hz
  obtain ⟨c,hc⟩ := hz
  exact norm_resolvent c hc (ht z)

end BridgeSpectrum
