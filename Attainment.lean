import Minmax

/-! Direct attainment below the anchor threshold, without compact embedding.
D has the complete form norm, so its inner product is the sum of the energy
and the physical inner product. -/
noncomputable section
open Filter
open scoped Topology RealInnerProductSpace
namespace BridgeSpectrum

variable {D H K : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [NormedSpace ℝ K]

/-- The form energy when D carries the graph norm. -/
def energy (L : D →L[ℝ] H) (x : D) : ℝ := ‖x‖^2 - ‖L x‖^2

/-- Form-domain eigen-equation tested on the entire domain. -/
def WeakMode (L : D →L[ℝ] H) (r : ℝ) (x : D) : Prop :=
  ∀ y : D, ⟪x,y⟫ = (1+r)*⟪L x,L y⟫

variable {L : D →L[ℝ] H} {g : K → ℝ} {b δ r : ℝ}
  {W : Submodule ℝ D}

def shell (L : D →L[ℝ] H) (W : Submodule ℝ D) : Set ℝ :=
  {a | ∃ x ∈ W, ‖L x‖ = 1 ∧ energy L x = a}

theorem shell_normalize (hL : Function.Injective L) {x : D} (hx : x ∈ W) (hn : x ≠ 0) :
    energy L x / ‖L x‖ ^ 2 ∈ shell L W := by
  have h : 0 < ‖L x‖ := norm_pos_iff.mpr ((map_ne_zero_iff L hL).mpr hn)
  refine ⟨‖L x‖⁻¹ • x, W.smul_mem _ hx, ?_, ?_⟩
  · rw [map_smul,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr h.le),inv_mul_cancel₀ h.ne']
  · unfold energy
    rw [map_smul,norm_smul,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr h.le)]
    field_simp

theorem shell_bound (hL : Function.Injective L)
    (hc : ∀ x, 0 ≤ energy L x) {x : D} (hx : x ∈ W) :
    sInf (shell L W) * ‖L x‖ ^ 2 ≤ energy L x := by
  by_cases h : x = 0
  · simpa [h] using hc 0
  have he : BddBelow (shell L W) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨y,_,_,rfl⟩
    exact hc y
  have hpos : 0 < ‖L x‖ := norm_pos_iff.mpr ((map_ne_zero_iff L hL).mpr h)
  exact (le_div_iff₀ (by positivity : 0 < ‖L x‖^2)).mp
    (csInf_le he (shell_normalize hL hx h))

private theorem mass_absorb (a p u b e r : ℝ) (ha : 0 ≤ a) (_hp : 0 ≤ p)
    (_hu : 0 ≤ u) (h1 : 7/8*a ≤ p+u) (h2 : u^2 = b*e) (h3 : b*r ≤ 1/4) :
    a^2 ≤ 8*p^2 + 8*b*(e-r*a^2) := by
  have hx := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 7/8*a) h1 2
  have hy := mul_le_mul_of_nonneg_right h3 (sq_nonneg a)
  nlinarith [sq_nonneg (p-u),sq_nonneg a]

theorem mass_control (C : Comparison L.toLinearMap (energy L) g δ b)
    (hc : ∀ x, 0 ≤ energy L x) (hd : δ ≤ 1/8) (hs : b*r ≤ 1/4) (x : D) :
    ‖L x‖^2 ≤ 8*‖C.P x‖^2 + 8*b*(energy L x - r*‖L x‖^2) := by
  have ha : ‖L x - C.J (C.P x)‖ ≤ δ * ‖L x‖ + Real.sqrt (b * energy L x) :=
    C.approx x
  have ht := norm_sub_norm_le (L x) (C.J (C.P x))
  rw [C.J.norm_map] at ht
  have hx := mul_le_mul_of_nonneg_right hd (norm_nonneg (L x))
  exact mass_absorb _ _ _ _ _ _ (norm_nonneg _) (norm_nonneg _)
    (Real.sqrt_nonneg (b * energy L x)) (by linarith)
    (Real.sq_sqrt (mul_nonneg C.b0.le (hc x))) hs

def errorBound (b r u v p : ℝ) : ℝ :=
  (1+r) * (8*p^2 + 8*b*(2*(u-r)+2*(v-r))) + (2*(u-r)+2*(v-r))

theorem compact_estimate (C : Comparison L.toLinearMap (energy L) g δ b)
    (hc : ∀ x, 0 ≤ energy L x) (hd : δ ≤ 1/8)
    (hr : 0 ≤ r) (hs : b*r ≤ 1/4)
    (hmin : ∀ x ∈ W, r * ‖L x‖^2 ≤ energy L x)
    {x y : D} (hx : x ∈ W) (hy : y ∈ W) (nx : ‖L x‖ = 1) (ny : ‖L y‖ = 1) :
    dist x y ^ 2 ≤ errorBound b r (energy L x) (energy L y) (dist (C.P x) (C.P y)) := by
  have hdiff : energy L (x-y) - r * ‖L (x-y)‖^2 ≤
      2*(energy L x - r)+2*(energy L y - r) := by
    have h := hmin (x+y) (W.add_mem hx hy)
    unfold energy at *
    rw [map_add,norm_add_sq_real,norm_add_sq_real,nx,ny] at h
    rw [map_sub,norm_sub_sq_real,norm_sub_sq_real,nx,ny]
    linarith
  have hu := mass_control C hc hd hs (x-y)
  rw [map_sub C.P] at hu
  let a := 2*(energy L x-r)+2*(energy L y-r)
  have upl : ‖L (x-y)‖^2 ≤ 8*‖C.P x-C.P y‖^2 + 8*b*a :=
    hu.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hdiff
      (mul_nonneg (by norm_num) C.b0.le)))
  have hq := mul_le_mul_of_nonneg_left upl (by linarith : 0 ≤ 1+r)
  rw [dist_eq_norm,dist_eq_norm]
  unfold errorBound
  unfold a at hq
  unfold energy at *
  linarith

omit [InnerProductSpace ℝ D] [NormedSpace ℝ K] in
private theorem joint_cauchy {f : ℕ → D} {y : ℕ → K} {v : K}
    (b r : ℝ) {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 r))
    (hy : Tendsto y atTop (𝓝 v))
    (he : ∀ i j, dist (f i) (f j)^2 ≤ errorBound b r (u i) (u j) (dist (y i) (y j))) :
    CauchySeq f := by
  have h₁ : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop := by
    apply tendsto_atTop.2
    intro n
    exact (eventually_ge_atTop (n,n)).mono fun _ h => h.1
  have h₂ : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop := by
    apply tendsto_atTop.2
    intro n
    exact (eventually_ge_atTop (n,n)).mono fun _ h => h.2
  have h₃ := (hy.comp h₁).dist (hy.comp h₂)
  rw [dist_self] at h₃
  have hb : Tendsto (fun ij : ℕ × ℕ =>
      errorBound b r (u ij.1) (u ij.2) (dist (y ij.1) (y ij.2))) atTop (𝓝 0) := by
    let F : ℝ × ℝ × ℝ → ℝ := fun z => errorBound b r z.1 z.2.1 z.2.2
    have hf : Continuous F := by unfold F errorBound; fun_prop
    have ht := hf.continuousAt.tendsto.comp
      ((hu.comp h₁).prodMk_nhds ((hu.comp h₂).prodMk_nhds h₃))
    simpa [Function.comp_def,F,errorBound] using ht
  rw [cauchySeq_iff_tendsto_dist_atTop_0]
  have hh := hb.sqrt
  rw [Real.sqrt_zero] at hh
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun _ => dist_nonneg)
  intro p
  exact Real.le_sqrt_of_sq_le (he p.1 p.2)


/-- The minimizing sequence is compact *in form norm* below the threshold.
The only compactness applied is to balls of the finite anchor space K. -/
theorem attain [CompleteSpace D] [FiniteDimensional ℝ K]
    (C : Comparison L.toLinearMap (energy L) g δ b)
    (hc : ∀ x, 0 ≤ energy L x) (hd : δ ≤ 1/8)
    (hw : IsClosed (W : Set D))
    (hn : (shell L W).Nonempty) (hs : b * sInf (shell L W) ≤ 1/4) :
    ∃ x ∈ W, ‖L x‖ = 1 ∧ energy L x = sInf (shell L W) := by
  haveI : ProperSpace K := FiniteDimensional.proper ℝ K
  let r := sInf (shell L W)
  have hl : ∀ a ∈ shell L W, (0:ℝ) ≤ a := by
    rintro _ ⟨y,_,_,rfl⟩
    exact hc y
  have hr : 0 ≤ r := le_csInf hn hl
  obtain ⟨u,hu,ht,hm⟩ := exists_seq_tendsto_sInf hn ⟨0,fun _ h => hl _ h⟩
  change ∀ n, ∃ x ∈ W, ‖L x‖ = 1 ∧ energy L x = u n at hm
  choose f hf hnorm hq using hm
  let rad := 1 + δ + Real.sqrt (b * u 0)
  have hb : ∀ n, C.P (f n) ∈ Metric.closedBall (0:K) rad := by
    intro n
    rw [Metric.mem_closedBall,dist_zero_right]
    have h := norm_sub_norm_le (C.J (C.P (f n))) (L (f n))
    rw [C.J.norm_map, norm_sub_rev, hnorm] at h
    have ha : ‖L (f n) - C.J (C.P (f n))‖ ≤
        δ * ‖L (f n)‖ + Real.sqrt (b * energy L (f n)) := C.approx _
    rw [hnorm,hq] at ha
    have hl' := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hu (Nat.zero_le n)) C.b0.le)
    unfold rad
    linarith
  obtain ⟨v,_,φ,hφ,hconv⟩ := (isCompact_closedBall (0:K) rad).tendsto_subseq hb
  have hj : CauchySeq (f ∘ φ) := by
    refine joint_cauchy b r (ht.comp hφ.tendsto_atTop) hconv ?_
    intro i j
    have hi := compact_estimate C hc hd hr hs
      (fun _ h => shell_bound (show Function.Injective L from C.incl) hc h)
      (hf (φ i)) (hf (φ j)) (hnorm _) (hnorm _)
    rw [hq,hq] at hi
    exact hi
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hj
  refine ⟨x,hw.mem_of_tendsto hx (Eventually.of_forall fun i => hf (φ i)),?_,?_⟩
  · have hh := (L.continuous.continuousAt.tendsto.comp hx).norm
    exact tendsto_nhds_unique hh (by simp [Function.comp_def, hnorm])
  · have hcont : Continuous (energy L) := by unfold energy; fun_prop
    have hh := hcont.continuousAt.tendsto.comp hx
    exact tendsto_nhds_unique hh (by simpa [Function.comp_def,hq] using
      (ht.comp hφ.tendsto_atTop))

private theorem vanish_linear {u v : ℝ} (h : ∀ t : ℝ, 0 ≤ 2*t*u + v) : u = 0 := by
  by_contra hn
  have hneg : 2*((-1-v)/(2*u))*u + v = -1 := by
    field_simp
    ring
  linarith [h ((-1-v)/(2*u))]

theorem restricted_mode (hmin : ∀ y ∈ W, r * ‖L y‖^2 ≤ energy L y)
    {x : D} (hx : x ∈ W) (he : energy L x = r * ‖L x‖^2) :
    ∀ y ∈ W, ⟪x,y⟫ = (1+r)*⟪L x,L y⟫ := by
  intro y hy
  apply sub_eq_zero.mp
  apply vanish_linear (v := ‖y‖^2 - (1+r)*‖L y‖^2)
  intro t
  have h := hmin (t • x + y) (W.add_mem (W.smul_mem _ hx) hy)
  unfold energy at h he
  rw [map_add,map_smul,norm_add_sq_real,norm_add_sq_real,
    real_inner_smul_left,real_inner_smul_left,norm_smul,norm_smul,
    mul_pow,mul_pow,Real.norm_eq_abs,sq_abs] at h
  linarith [congrArg (fun z : ℝ => t^2*z) he]

theorem mode_energy {x : D} (h : WeakMode L r x) :
    energy L x = r * ‖L x‖^2 := by
  have hl := h x
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at hl
  unfold energy
  linarith

end BridgeSpectrum
