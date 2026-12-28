import SignalFit

/-! The time-rescaled semigroup is the norm limit of the implicit Euler scheme of
the closed midpoint form, extended at time zero by the identity. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal RealInnerProductSpace
namespace MaxwellNetwork.Roots
open BridgeSpectrum
variable {n : ℕ}

variable (hn : 3 ≤ n) {T s : ℝ}

/-- Heat of the actual physical form. No choice of the action on high modes is involved. -/
def midpointHeat (T s : ℝ) : Physical hn T →L[ℝ] Physical hn T :=
  if h : 0 < s / physicalGap hn T then
    (Form.graphNorm (inclusion hn T) (energy_positive hn T)).heat h
  else ContinuousLinearMap.id ℝ _

theorem midpoint_contract (T s : ℝ) (z : Physical hn T) : ‖midpointHeat hn T s z‖ ≤ ‖z‖ := by
  unfold midpointHeat
  split
  · rename_i ht
    let Q := Form.graphNorm (inclusion hn T) (energy_positive hn T)
    exact ((Q.heat ht).le_opNorm z).trans (by
      simpa using mul_le_mul_of_nonneg_right (Q.heat_contract ht) (norm_nonneg z))
  exact le_rfl

theorem midpoint_on_mode (hg : 0 < physicalGap hn T) (hs : 0 ≤ s)
    {y : formDomain hn T} (hy : WeakMode (inclusion hn T) (physicalGap hn T) y) :
    midpointHeat hn T s (inclusion hn T y) = exp (-s) • inclusion hn T y := by
  rcases hs.eq_or_lt with h|h
  · subst s; simp [midpointHeat]
  let Q := Form.graphNorm (inclusion hn T) (energy_positive hn T)
  have he : ∀ z, Q.B y z = physicalGap hn T * ⟪Q.L y,Q.L z⟫ := by
    intro z
    change ⟪y,z⟫ - ⟪inclusion hn T y,inclusion hn T z⟫ =
      physicalGap hn T * ⟪inclusion hn T y,inclusion hn T z⟫
    rw [hy z];ring
  rw [midpointHeat,dif_pos (div_pos h hg)]
  simpa only [div_mul_cancel₀ _ hg.ne'] using Q.exponential (div_pos h hg) hg.le he

def midpointCorrelation (T s : ℝ) (a b : Vertices n) : ℝ :=
  if ht : 0 < T then ⟪response hn ht a, midpointHeat hn T s (response hn ht b)⟫ else 0

theorem contraction_signal_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : H →L[ℝ] H) (hc : ∀ z, ‖A z‖ ≤ ‖z‖)
    {x y u v w : H} {p q d t : ℝ} (hp : ‖x-u‖ ≤ p) (hq : ‖y-v‖ ≤ q)
    (hd : ‖w-v‖ ≤ d) (he : A w = t • w) (ht : ‖t‖ ≤ 1) :
    |⟪x,A y⟫ - t*⟪u,v⟫| ≤ p*(q+‖v‖) + ‖u‖*(q+2*d) := by
  have hx := (norm_nonneg _).trans hp
  have h₁ : ‖A y‖ ≤ q+‖v‖ :=
    (hc y).trans (by linarith [norm_sub_norm_le y v])
  have h₂ : ‖A y - t • v‖ ≤ q+2*d := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (A w) _).trans ?_
    rw [← map_sub,he,← smul_sub,norm_smul]
    have hh := norm_sub_le_norm_sub_add_norm_sub y v w
    rw [norm_sub_rev v w] at hh
    linarith [hc (y-w),mul_le_of_le_one_left (norm_nonneg (w-v)) ht]
  have hh : ⟪x,A y⟫ - t*⟪u,v⟫ = ⟪x-u,A y⟫ + ⟪u,A y - t • v⟫ := by
    rw [inner_sub_left,inner_sub_right,real_inner_smul_right];ring
  rw [hh]
  exact (abs_add_le _ _).trans (add_le_add ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul hp h₁ (norm_nonneg _) hx)) ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _))))

/-- Corollary 8.1. Uniformity includes the initial instant and arbitrary late times.
Only the second coefficient vector needs to have sum zero. -/
theorem maxwell_directional_correlations (a b : Vertices n)
    (hb : ∑ i, b i = 0) :
    Tendsto (fun T : ℝ => ⨆ s : Set.Ici (0:ℝ), |midpointCorrelation hn T s.val a b -
      exp (-s.val)/(n:ℝ) * (∑ i, a i * b i)|) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨r,hr,hs,hw⟩ := choose_box hn (by norm_num : (0:ℝ) < 1/4)
  obtain ⟨δ,hd,hl⟩ := (exterior_dirichlet_iff_localizes hn hr hs).mp
    ⟨1/8,by norm_num,arc_dirichlet hn (by norm_num)⟩
  have hA := signal_limit hn hr hs a
  have hB := signal_limit hn hr hs b
  have hD := (((leakage_limit hn hd).const_mul 2).mul_const (‖normalizedSignal b‖^2)).sqrt
  have hU := (hA.mul (hB.add_const ‖normalizedSignal b‖)).add
    ((hB.add (hD.const_mul 2)).const_mul ‖normalizedSignal a‖)
  simp only [zero_mul,mul_zero,sqrt_zero,add_zero,zero_add] at hU
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU ?_ ?_
  · exact Eventually.of_forall fun T => Real.sSup_nonneg fun _ ⟨_,h⟩ => h ▸ abs_nonneg _
  filter_upwards [self_mem_nhdsWithin,(maxwell_continuous_spectrum hn).1,
    signal_recover_eventually hn hr hs (by linarith) hd hl] with T ht' hg hfit
  have ht : 0 < T := ht'
  obtain ⟨y,hy,hy'⟩ := hfit ht b hb
  refine ciSup_le fun s => ?_
  have hx := signal_distance hn ht hr hs a
  have hz := signal_distance hn ht hr hs b
  have h := contraction_signal_bound _ (midpoint_contract hn T s.val) hx hz hy'
    (midpoint_on_mode hn hg.1 s.property hy)
    (by rw [Real.norm_of_nonneg (exp_pos _).le]; exact exp_le_one_iff.mpr (neg_nonpos.mpr s.property))
  rw [LinearIsometry.inner_map_map,signal_covariance,LinearIsometry.norm_map,
    LinearIsometry.norm_map] at h
  rw [midpointCorrelation,dif_pos ht,show exp (-s.val)/(n:ℝ) * (∑ i, a i * b i) =
    exp (-s.val) * (1/(n:ℝ)*(∑ i, a i * b i)) by ring]
  exact h

end MaxwellNetwork.Roots
