import Heat

/-! A comparison of separated spectral clusters by testing each low vector
against the opposite high space. A slice is specified by eigen-equations
and a Rayleigh bound on the orthogonal complement. -/
open scoped Topology RealInnerProductSpace
noncomputable section
namespace BridgeSpectrum
variable {D H K : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  {A : Form D H} {G : Form K H} {n m : ℕ} {t lo hi : ℝ}

/-- t is reciprocal to the cutoff. Low energies are ≤ lo/t and the
orthogonal complement has energies ≥ hi/t, always in Rayleigh quotient. -/
structure Slice (A : Form D H) (n : ℕ) (t lo hi : ℝ) where
  v : Fin n → D
  r : Fin n → ℝ
  orth : Ortho A.L v
  pos : ∀ i, 0 ≤ r i
  eigen : ∀ i y, A.B (v i) y = r i * ⟪A.L (v i), A.L y⟫
  low : ∀ i, t * r i ≤ lo
  high : ∀ y ∈ rest A.L v, hi * ‖A.L y‖^2 ≤ t * A.q y

namespace Slice
variable (S : Slice A n t lo hi)
def vec (i : Fin n) := A.L (S.v i)
def part (z : H) : H := ∑ i, ⟪S.vec i,z⟫ • S.vec i
def proj : H →L[ℝ] H := ∑ i, (innerSL ℝ (S.vec i)).smulRight (S.vec i)

theorem proj_eq (z : H) : S.proj z = S.part z := by
  simp [proj,part,ContinuousLinearMap.sum_apply,innerSL_apply]

theorem unit (i : Fin n) : ‖S.vec i‖ = 1 := by
  have h : ⟪S.vec i,S.vec i⟫ = 1 := (S.orth i i).trans (if_pos rfl)
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (S.vec i)]

theorem ortho (i : Fin n) (z : H) : ⟪S.vec i,z-S.part z⟫ = 0 := by
  have hh (j : Fin n) : ⟪S.vec i,S.vec j⟫ = if i = j then 1 else 0 := S.orth i j
  simp [part,inner_sub_right,inner_sum,real_inner_smul_right,hh]

theorem orth_sum {w : H} (h : ∀ i, ⟪S.vec i,w⟫ = 0) (z : H) :
    ⟪S.part z,w⟫ = 0 := by
  simp [part,sum_inner,real_inner_smul_left,h]

theorem symmetric (x y : H) : ⟪S.part x,y⟫ = ⟪x,S.part y⟫ := by
  unfold part
  rw [sum_inner,inner_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left,real_inner_smul_right,real_inner_comm x (S.vec i),mul_comm]

theorem tail_sq (x : H) : ⟪x,x-S.part x⟫ = ‖x-S.part x‖^2 := by
  rw [← real_inner_self_eq_norm_sq]
  conv_rhs => rw [inner_sub_left,S.orth_sum (fun i => S.ortho i x),sub_zero]

variable [CompleteSpace D] [CompleteSpace H] [CompleteSpace K]

theorem high_response (ht : 0 < t) (hh : 1 ≤ hi)
    {z : H} (hz : ∀ i, ⟪S.vec i,z⟫ = 0) :
    (∀ i, ⟪S.vec i,A.R ht z⟫ = 0) ∧ ‖A.R ht z‖ ≤ (1/2)*‖z‖ := by
  have ho (i : Fin n) : ⟪S.vec i,A.R ht z⟫ = 0 := by
    rw [← A.symmetric ht]
    have he : A.R ht (S.vec i) = (1+t*S.r i)⁻¹ • S.vec i :=
      A.scalar_response ht (S.pos i) (S.eigen i)
    rw [he,real_inner_smul_left,hz,mul_zero]
  have hl := S.high (A.solve ht z) ho
  change hi * ‖A.R ht z‖^2 ≤ _ at hl
  have hx := (A.diagonal ht z).le.trans (real_inner_le_norm _ _)
  refine ⟨ho,?_⟩
  rcases (norm_nonneg (A.R ht z)).eq_or_lt with h0|hp
  · rw [← h0]; positivity
  apply le_of_mul_le_mul_right _ hp
  linarith [mul_le_mul_of_nonneg_right hh (sq_nonneg ‖A.R ht z‖)]

variable {l' h' : ℝ}

theorem leakage (T : Slice G m t l' h') (ht : 0 < t)
    (hlo : lo < 1) (hh : 1 ≤ h') (i : Fin n) :
    ‖S.vec i - T.part (S.vec i)‖ ≤ (4/(1-lo)) * ‖A.R ht-G.R ht‖ := by
  let x := S.vec i
  let y := x - T.part x
  let e := ‖A.R ht-G.R ht‖
  have he : 0 ≤ e := norm_nonneg _
  have hgap : 0 < 1-lo := sub_pos.mpr hlo
  have hlam : 0 < 1+t*S.r i := by have := S.pos i; positivity
  have hγ : (1-lo)/4 ≤ (1+t*S.r i)⁻¹-1/2 := by
    rw [le_sub_iff_add_le, ← one_div,le_div_iff₀ hlam]
    nlinarith [S.low i,mul_nonneg hgap.le (sub_nonneg.mpr (S.low i)),
      sq_nonneg (1-lo)]
  obtain ⟨ho,hy⟩ := T.high_response ht hh (fun j => T.ortho j x)
  change ‖G.R ht y‖ ≤ (1/2)*‖y‖ at hy
  have hcross : ⟪G.R ht x,y⟫ ≤ (1/2)*‖y‖^2 := by
    rw [G.symmetric ht]
    have hz : ⟪y,G.R ht y⟫ = ⟪x,G.R ht y⟫ := by
      change ⟪x-T.part x,G.R ht y⟫ = _
      rw [inner_sub_left,T.orth_sum ho x,sub_zero]
    rw [← hz]
    exact (real_inner_le_norm _ _).trans
      (by nlinarith [mul_le_mul_of_nonneg_left hy (norm_nonneg y)])
  have hA : A.R ht x = (1+t*S.r i)⁻¹ • x := A.scalar_response ht (S.pos i) (S.eigen i)
  have hB : ⟪x,y⟫ = ‖y‖^2 := T.tail_sq x
  have hC : ⟪A.R ht x-G.R ht x,y⟫ ≤ e*‖y‖ := by
    have h := (A.R ht-G.R ht).le_opNorm x
    rw [show ‖x‖ = 1 from S.unit i,mul_one,ContinuousLinearMap.sub_apply] at h
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  rw [inner_sub_left,hA,real_inner_smul_left,hB] at hC
  change ‖y‖ ≤ 4/(1-lo)*e
  rw [div_mul_eq_mul_div,le_div_iff₀ hgap]
  rcases (norm_nonneg y).eq_or_lt with h0|hp
  · rw [← h0,zero_mul]; positivity
  apply le_of_mul_le_mul_right _ hp
  linarith only [hcross,hC,mul_le_mul_of_nonneg_right hγ (sq_nonneg ‖y‖)]


omit [CompleteSpace D] [CompleteSpace K] [CompleteSpace H] in
theorem projection_error (T : Slice G m t l' h') {e f : ℝ} (he : 0 ≤ e) (hf : 0 ≤ f)
    (hs : ∀ i, ‖S.vec i-T.part (S.vec i)‖ ≤ e)
    (ht : ∀ i, ‖T.vec i-S.part (T.vec i)‖ ≤ f) :
    ‖S.proj - T.proj‖ ≤ n*e + m*f := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  have h1 : ‖S.proj (z-T.proj z)‖ ≤ n*e*‖z‖ := by
    rw [S.proj_eq,T.proj_eq]
    unfold part
    apply (norm_sum_le _ _).trans
    have hr : ∀ i : Fin n, ‖⟪S.vec i,z-T.part z⟫ • S.vec i‖ ≤ e*‖z‖ := by
      intro i
      rw [norm_smul,S.unit,mul_one,Real.norm_eq_abs,inner_sub_right,← T.symmetric,
          ← inner_sub_left]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hs i) (norm_nonneg _))
    apply (Finset.sum_le_sum (fun i _ => hr i)).trans
    simp [mul_assoc]
  have h2 : ‖T.proj z-S.proj (T.proj z)‖ ≤ m*f*‖z‖ := by
    rw [T.proj_eq]
    unfold part
    rw [map_sum,← Finset.sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    have hr (i : Fin m) :
        ‖⟪T.vec i,z⟫ • T.vec i-S.proj (⟪T.vec i,z⟫ • T.vec i)‖ ≤ f*‖z‖ := by
      rw [map_smul,← smul_sub,S.proj_eq,norm_smul,Real.norm_eq_abs,mul_comm f]
      apply mul_le_mul _ (ht i) (norm_nonneg _) (norm_nonneg _)
      simpa [T.unit] using abs_real_inner_le_norm (T.vec i) z
    apply (Finset.sum_le_sum (fun i _ => hr i)).trans
    simp [mul_assoc]
  rw [map_sub] at h1
  rw [ContinuousLinearMap.sub_apply,add_mul]
  have h := norm_sub_le (S.proj z-S.proj (T.proj z)) (T.proj z-S.proj (T.proj z))
  rw [sub_sub_sub_cancel_right] at h
  exact h.trans (add_le_add h1 h2)

theorem cluster_estimate (T : Slice G m t l' h')
    (ht : 0 < t) (hlo : lo < 1) (hlo' : l' < 1)
    (hh : 1 ≤ hi) (hh' : 1 ≤ h') :
    ‖S.proj-T.proj‖ ≤ (n * (4/(1-lo)) + m * (4/(1-l'))) * ‖A.R ht - G.R ht‖ := by
  have hu : 0 < 1-lo := sub_pos.mpr hlo
  have hv : 0 < 1-l' := sub_pos.mpr hlo'
  rw [add_mul,mul_assoc,mul_assoc]
  refine S.projection_error T (by positivity) (by positivity) (S.leakage T ht hlo hh') ?_
  intro i
  rw [norm_sub_rev (A.R ht) (G.R ht)]
  exact T.leakage S ht hlo' hh i

end Slice
end BridgeSpectrum
