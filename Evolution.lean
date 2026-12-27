import Addition
noncomputable section
open Filter
open scoped Topology
namespace BridgeSpectrum
variable {H D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {s t : ℝ}

private theorem factor_two {A B C Z : H →L[ℝ] H} {r : ℝ}
    (hc : ‖C‖ ≤ 1) (h : C - A*B = C*(1-A)*(1-B))
    (ha : Commute Z A) (hb : Commute Z B)
    (hu : ‖Z*(1-A)‖ ≤ r) (hv : ‖Z*(1-B)‖ ≤ r) :
    ‖(C-A*B)*Z^2‖ ≤ r^2 := by
  have h₁ := (Commute.one_right Z).sub_right ha
  have h₂ := (Commute.one_right Z).sub_right hb
  have he : (C-A*B)*Z^2 = C*((Z*(1-A))*(Z*(1-B))) := by
    rw [h,mul_assoc C,mul_assoc C,← ((h₁.mul_right h₂).pow_left 2).eq,
        mul_assoc Z (1-A),← mul_assoc (1-A),← h₁.eq]
    simp only [sq,mul_assoc]
  rw [he,sq]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hc).trans
    ((norm_mul_le _ _).trans (mul_le_mul hu hv (norm_nonneg _) ((norm_nonneg _).trans hu))))

namespace Form
variable [CompleteSpace D] [CompleteSpace H] (Q : Form D H)

theorem split_step (hs : 0 < s) (ht : 0 < t) (hu : 0 < s+t) {m : ℕ} (hm : 0 < m) :
    ‖Q.R hu ^ (4*m) - (Q.R hs * Q.R ht) ^ (4*m)‖ ≤ 16/(m:ℝ) := by
  let C := Q.R hu
  let A := Q.R hs
  let B := Q.R ht
  have hc : ‖C‖ ≤ 1 := Q.norm_R hu
  have ha : ‖A‖ ≤ 1 := Q.norm_R hs
  have hb : ‖B‖ ≤ 1 := Q.norm_R ht
  have hab : Commute A B := Q.R_commute hs ht
  have hca : Commute C A := Q.R_commute hu hs
  have hcb : Commute C B := Q.R_commute hu ht
  have hx : ‖A*B‖ ≤ 1 := (norm_mul_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hb).trans ha)
  have he : C-A*B=C*(1-A)*(1-B) := Q.local_error hs ht hu
  have h1 : ‖C^m * (1-B)‖ ≤ 2/(m:ℝ) := by
    have hp : 0 < t+s := by positivity
    have hh : C = Q.R hp := by unfold C; congr 1; exact add_comm _ _
    rw [hh]
    exact Q.step_compare ht hs hp hm
  have h2 : ‖(A*B)^m*(1-A)‖ ≤ 2/(m:ℝ) := by
    rw [hab.mul_pow,(hab.pow_left m |>.pow_right m).eq,mul_assoc]
    exact (norm_mul_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (norm_power hb _)).trans (Q.smooth_step hs hm))
  have h3 : ‖(A*B)^m*(1-B)‖ ≤ 2/(m:ℝ) := by
    rw [hab.mul_pow,mul_assoc]
    exact (norm_mul_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (norm_power ha _)).trans (Q.smooth_step ht hm))
  have e1 := factor_two hc he (hca.pow_left m) (hcb.pow_left m)
    (Q.step_compare hs ht hu hm) h1
  have e2 := factor_two hc he (((Commute.refl A).mul_left hab.symm).pow_left m)
    ((hab.mul_left (Commute.refl B)).pow_left m) h2 h3
  rw [sq (C^m),← pow_add] at e1
  rw [sq ((A*B)^m),← pow_add] at e2
  rw [show 4*m=(m+m)+(m+m) by omega]
  refine (power_comparison hc hx (hca.mul_right hcb)).trans ?_
  apply (add_le_add (mul_le_mul_of_nonneg_left e1 (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left e2 (Nat.cast_nonneg _))).trans
  push_cast
  have hmp : 0 < (m:ℝ) := by positivity
  apply le_of_eq
  field_simp
  ring

theorem euler_add (hs : 0 < s) (ht : 0 < t) (j : ℕ) :
    ‖Q.euler (add_pos hs ht) j - Q.euler hs j * Q.euler ht j‖ ≤ 16*(1/2:ℝ)^j := by
  have h := Q.split_step (step_pos hs j) (step_pos ht j) (add_pos (step_pos hs j)
    (step_pos ht j)) (by positivity : 0 < 2^j)
  have he : Q.R (step_pos (add_pos hs ht) j) =
      Q.R (add_pos (step_pos hs j) (step_pos ht j)) := by congr 1; rw [add_div]
  rw [euler,euler,euler,he,← (Q.R_commute (step_pos hs j) (step_pos ht j)).mul_pow]
  apply h.trans
  rw [Nat.cast_pow,Nat.cast_ofNat,div_pow,one_pow,← mul_div_assoc,mul_one]

/-- The law at arbitrary positive times, including when the form is lifted
from a proper subspace of H. -/
theorem heat_add (hs : 0 < s) (ht : 0 < t) :
    Q.heat (add_pos hs ht) = Q.heat hs * Q.heat ht := by
  have h1 := ((Q.euler_tendsto (add_pos hs ht)).sub
    ((Q.euler_tendsto hs).mul (Q.euler_tendsto ht))).norm
  have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ)<1)).const_mul 16
  rw [mul_zero] at h2
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
    (le_of_tendsto_of_tendsto' h1 h2 (Q.euler_add hs ht)) (norm_nonneg _)))

end Form
end BridgeSpectrum
