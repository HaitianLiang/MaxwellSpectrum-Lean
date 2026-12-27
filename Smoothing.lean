import ResolveCompare
noncomputable section
open scoped RealInnerProductSpace
namespace BridgeSpectrum
namespace Form
variable {D H : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace D] [CompleteSpace H] {s : ℝ} (A : Form D H)

theorem positive_pow (hs : 0 < s) (n : ℕ) (x : H) :
    ‖(A.R hs ^ n) x‖ ^2 ≤ ⟪x,(A.R hs ^ n) x⟫ := by
  induction n using Nat.twoStepInduction generalizing x with
  | zero => simp [real_inner_self_eq_norm_sq]
  | one => simpa using A.positive hs x
  | more k ih _ =>
    rw [pow_succ' (A.R hs) (k+1),pow_succ (A.R hs) k,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
        ← A.symmetric hs]
    exact (pow_le_pow_left₀ (norm_nonneg _) (A.contract hs _) 2).trans (ih _)

theorem smooth_step (hs : 0 < s) {n : ℕ} (hn : 0 < n) :
    ‖A.R hs ^ n * (1 - A.R hs)‖ ≤ 2 / (n:ℝ) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  let R := A.R hs
  let y := x - R x
  let w := (R ^ n) y
  have hi (i : ℕ) (h : i ∈ Finset.range n) :
      ‖w‖^2 ≤ ⟪(R ^ i) x - (R ^ (i+1)) x,w⟫ := by
    have he : (R ^ i) x - (R ^ (i+1)) x = (R ^ i) y := by
      rw [pow_succ,ContinuousLinearMap.mul_apply,← map_sub]
    have hw : w = (R ^ (n-i)) ((R ^ i) y) := by
      rw [← ContinuousLinearMap.mul_apply,← pow_add,Nat.sub_add_cancel
        (Finset.mem_range.mp h).le]
    rw [he,hw]
    exact A.positive_pow hs _ _
  have hsum := Finset.sum_le_sum hi
  rw [← sum_inner,Finset.sum_range_sub' (fun j => (R^j) x),Finset.sum_const,
    Finset.card_range,nsmul_eq_mul,pow_zero,ContinuousLinearMap.one_apply] at hsum
  have hnorm : ‖x-(R^n) x‖ ≤ ‖x‖ := by
    have h := A.positive_pow hs n x
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sub_sq_real]
    change ‖(R^n) x‖^2 ≤ ⟪x,(R^n) x⟫ at h
    linarith [sq_nonneg ‖(R^n) x‖]
  have hfin := hsum.trans ((real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)))
  change ‖w‖ ≤ 2 / (n:ℝ) * ‖x‖
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < (n:ℝ))]
  rcases (norm_nonneg w).eq_or_lt with h0|hp
  · rw [← h0,zero_mul]; positivity
  apply le_of_mul_le_mul_right _ hp
  linarith [mul_nonneg (norm_nonneg x) (norm_nonneg w)]

omit [CompleteSpace D] [CompleteSpace H] in
theorem uniqueness (hs : 0 < s) (x : D)
    (h : ∀ y : D, ⟪A.L x,A.L y⟫ + s*A.B x y = 0) : x = 0 := by
  have hq := h x
  rw [real_inner_self_eq_norm_sq] at hq
  have hp := A.pos x
  have hm := sq_nonneg ‖A.L x‖
  have hz : A.B x x = 0 := by
    apply le_antisymm _ hp
    apply le_of_mul_le_mul_left _ hs
    linarith
  rw [hz] at hq
  have hc := A.closed x
  rw [hz] at hc
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg x])

theorem double_left (hs : 0 < s) (ht : 0 < 2*s) :
    A.R ht * A.R hs = A.R ht + A.R ht - A.R hs := by
  ext z
  have h : A.solve ht (A.R hs z) - (A.solve ht z + A.solve ht z - A.solve hs z) = 0 := by
    apply A.uniqueness ht
    intro y
    simp only [map_sub,map_add,inner_add_left,inner_sub_left,
      ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply]
    have e1 := A.weak hs z y
    have e2 := A.weak ht z y
    have e3 := A.weak ht (A.R hs z) y
    change ⟪A.L (A.solve hs z),A.L y⟫ + _ = _ at e1
    change ⟪A.L (A.solve ht z),A.L y⟫ + _ = _ at e2
    change ⟪A.L (A.solve ht (A.R hs z)),A.L y⟫ + _ = ⟪A.L (A.solve hs z),A.L y⟫ at e3
    linarith
  have he := congrArg A.L (sub_eq_zero.mp h)
  rw [map_sub,map_add] at he
  exact he

theorem double_commute (hs : 0 < s) (ht : 0 < 2*s) : Commute (A.R ht) (A.R hs) := by
  have hh (x : H) : A.R ht (A.R hs x) = A.R ht x + A.R ht x - A.R hs x := by
    change (A.R ht * A.R hs) x = _
    rw [A.double_left hs ht]
    rfl
  apply ContinuousLinearMap.ext
  intro z
  apply ext_inner_right ℝ
  intro w
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,A.symmetric hs,
    A.symmetric ht z (A.R hs w),hh z,hh w]
  simp only [inner_sub_left,inner_sub_right,inner_add_left,inner_add_right,A.symmetric]

end Form

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {A B : H →L[ℝ] H}

theorem norm_power (ha : ‖A‖ ≤ 1) (n : ℕ) : ‖A^n‖ ≤ 1 := by
  induction n with
  | zero => rw [pow_zero]; exact ContinuousLinearMap.norm_id_le
  | succ n ih =>
    rw [pow_succ]
    exact (norm_mul_le _ _).trans ((mul_le_mul ih ha (norm_nonneg _) zero_le_one).trans
      (by norm_num))

theorem power_difference (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) (n : ℕ)
    (Z : H →L[ℝ] H) (hz : Commute B Z) :
    ‖(A^n-B^n)*Z‖ ≤ n*‖(A-B)*Z‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h :
        (A^(n+1)-B^(n+1))*Z = A^n*((A-B)*Z) + ((A^n-B^n)*Z)*B := by
      rw [mul_assoc (A^n-B^n) Z,← hz.eq,pow_succ,pow_succ]
      simp only [mul_sub,sub_mul,← mul_assoc]
      abel
    rw [h,Nat.cast_succ,add_mul,one_mul]
    apply (norm_add_le _ _).trans
    rw [add_comm ((n:ℝ)*_)]
    exact add_le_add ((norm_mul_le _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (norm_power ha _)))
      ((norm_mul_le _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) hb).trans ih))

end BridgeSpectrum
