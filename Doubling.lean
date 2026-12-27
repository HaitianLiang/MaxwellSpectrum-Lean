import Smoothing

/-! Mesh doubling for the backward Euler formula. All estimates are in the
operator norm and uniform in the time and form. -/
noncomputable section
namespace BridgeSpectrum
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {A B : H →L[ℝ] H}

theorem right_difference (_ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1)
    (hab : A*B=A+A-B) (n : ℕ) :
    ‖A^n * (1-B)‖ ≤ 2*‖A^n * (1-A)‖ := by
  have h : 1-B + (1-B) = 1-A + (1-A) - (1-A)*B := by
    rw [sub_mul,one_mul,hab]
    abel
  have he : (2:ℝ) • (A^n*(1-B)) =
      A^n*(1-A) + A^n*(1-A) - (A^n*(1-A))*B := by
    rw [two_smul,← mul_add,h,mul_sub (A^n) _ ((1-A)*B),mul_add,mul_assoc]
  have hh := congrArg (fun x : (H →L[ℝ] H) => ‖x‖) he
  dsimp only at hh
  have he2 := norm_smul (2:ℝ) (A^n*(1-B))
  rw [Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)] at he2
  have hh := he2.symm.trans hh
  let Z := A^n * (1-A)
  have hu := norm_sub_le (Z+Z) (Z*B)
  have hv := (norm_mul_le Z B).trans (mul_le_of_le_one_right (norm_nonneg _) hb)
  change 2 * ‖A^n * (1-B)‖ = ‖Z+Z-Z*B‖ at hh
  change ‖A^n * (1-B)‖ ≤ 2*‖Z‖
  linarith only [hh,hu,hv,norm_add_le Z Z,norm_nonneg Z]

theorem square_difference (ha : ‖A‖ ≤ 1)
    (hab : A*B=A+A-B) (Z : H →L[ℝ] H) (hz : Commute Z B) :
    ‖(A - B^2)*Z^2‖ ≤ ‖Z * (1-B)‖^2 := by
  have he : A-B^2 = A*(1-B)*(1-B) := by
    have h : A*(1-B) = B-A := by rw [mul_sub,mul_one,hab]; abel
    rw [h,mul_sub,mul_one,sub_mul,hab,sq]
    abel
  have hZ : Commute Z (1-B) := (Commute.one_right Z).sub_right hz
  have he' : (A-B^2)*Z^2 = A*((Z*(1-B))^2) := by
    rw [he,mul_assoc A,← sq, mul_assoc, (hZ.pow_left 2 |>.pow_right 2).eq.symm,
      hZ.mul_pow]
  rw [he',sq (Z*(1-B)),sq]
  exact (norm_mul_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) ha).trans (norm_mul_le _ _))

theorem power_comparison (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) (h : Commute A B)
    {n : ℕ} :
    ‖A^(n+n)-B^(n+n)‖ ≤
      n*‖(A-B)*A^n‖ + n*‖(A-B)*B^n‖ := by
  have hh : Commute (A^n) (B^n) := (h.pow_left n).pow_right n
  have he : A^(n+n)-B^(n+n) = (A^n-B^n)*A^n+(A^n-B^n)*B^n := by
    rw [pow_add,pow_add,sub_mul,sub_mul,hh.eq]
    abel
  rw [he]
  exact (norm_add_le _ _).trans
    (add_le_add (power_difference ha hb n _ (h.symm.pow_right n))
      (power_difference ha hb n _ ((Commute.refl B).pow_right n)))

namespace Form
variable {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [CompleteSpace D] [CompleteSpace H] (Q : Form D H) {s : ℝ}

theorem mesh_difference (hs : 0 < s) (ht : 0 < 2*s) {m : ℕ} (hm : 0 < m) :
    ‖Q.R ht ^ (4*m) - Q.R hs ^ (8*m)‖ ≤ 40/(m:ℝ) := by
  let A := Q.R ht
  let B := Q.R hs
  have ha : ‖A‖ ≤ 1 := Q.norm_R ht
  have hb : ‖B‖ ≤ 1 := Q.norm_R hs
  have hh : A*B = A+A-B := Q.double_left hs ht
  have h : Commute A B := Q.double_commute hs ht
  have h1 : ‖A^m*(1-B)‖ ≤ 4/(m:ℝ) := by
    apply (right_difference ha hb hh m).trans
    have hs' : ‖A^m*(1-A)‖ ≤ 2/(m:ℝ) := Q.smooth_step ht hm
    apply (mul_le_mul_of_nonneg_left hs' (by norm_num : (0:ℝ) ≤ 2)).trans
    rw [← mul_div_assoc]; norm_num
  have h2 : ‖(B^2)^m*(1-B)‖ ≤ 2/(m:ℝ) := by
    rw [← pow_mul]
    apply (Q.smooth_step hs (by omega : 0 < 2*m)).trans
    gcongr
    omega
  have b1 : ‖(A-B^2)*A^(m+m)‖ ≤ (4/(m:ℝ))^2 := by
    rw [pow_add,← sq]
    exact (square_difference ha hh _ (h.pow_left m)).trans
      (pow_le_pow_left₀ (norm_nonneg _) h1 2)
  have b2 : ‖(A-B^2)*(B^2)^(m+m)‖ ≤ (2/(m:ℝ))^2 := by
    rw [pow_add,← sq]
    exact (square_difference ha hh _ (((Commute.refl B).pow_left 2).pow_left m)).trans
      (pow_le_pow_left₀ (norm_nonneg _) h2 2)
  have hh' := power_comparison (n := m+m) ha (norm_power hb 2) (h.pow_right 2)
  change ‖A^(4*m)-B^(8*m)‖ ≤ _
  rw [show 4*m = (m+m)+(m+m) by omega,
      show 8*m = 2*((m+m)+(m+m)) by omega,pow_mul B]
  apply hh'.trans
  apply (add_le_add (mul_le_mul_of_nonneg_left b1 (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left b2 (Nat.cast_nonneg _))).trans
  push_cast
  have hmp : 0 < (m:ℝ) := by positivity
  apply le_of_eq
  field_simp
  ring

end Form
end BridgeSpectrum
