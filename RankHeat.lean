import Separation

/-! The lifted heat operator of the weighted two-state graph, on the whole
physical space including the orthogonal complement of the sector functions. -/
noncomputable section
open Filter
open scoped Topology RealInnerProductSpace
namespace BridgeSpectrum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {t : ℝ}

theorem Form.heat_orthogonal {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    [CompleteSpace D] (A : Form D H) (ht : 0 < t) {z : H}
    (hz : ∀ x, ⟪z,A.L x⟫ = 0) : A.heat ht z = 0 := by
  have hR {s : ℝ} (hs : 0 < s) : A.R hs z = 0 := by
    have h := A.positive hs z
    have he : ⟪z,A.R hs z⟫ = 0 := hz (A.solve hs z)
    rw [he] at h
    exact norm_eq_zero.mp (by nlinarith)
  apply tendsto_nhds_unique (A.euler_apply ht z)
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun j => ?_)
  have h : mesh j ≠ 0 := by unfold mesh; positivity
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero h
  change (0:H) = ((A.R (step_pos ht j)) ^ mesh j) z
  conv_rhs => lhs; rhs; rw [hk]
  rw [pow_succ,ContinuousLinearMap.mul_apply,hR,map_zero]

namespace Pair
variable {m n c : ℝ} (J : Vertices 2 →ₗᵢ[ℝ] H)

def chain (m n : ℝ) (hc : 0 < c) : Form (Vertices 2) H :=
  Form.lift J (c • (innerSL ℝ (contrast m n)).smulRight (innerSL ℝ (contrast m n)))
    (by
      intro x y
      change c*(⟪contrast m n,x⟫ * ⟪contrast m n,y⟫) =
        c*(⟪contrast m n,y⟫ * ⟪contrast m n,x⟫)
      rw [mul_comm ⟪contrast m n,x⟫])
    (by
      intro x
      change 0 ≤ c*(⟪contrast m n,x⟫ * ⟪contrast m n,x⟫)
      exact mul_nonneg hc.le (mul_self_nonneg _))

omit [CompleteSpace H] in
theorem chain_q (m n : ℝ) (hc : 0 < c) : (chain J m n hc).q = edge m n c := by
  ext x
  change c*(⟪contrast m n,x⟫ * ⟪contrast m n,x⟫) = c*⟪contrast m n,x⟫^2
  rw [sq]

def lineProj (w : H) : H →L[ℝ] H := (‖w‖^2)⁻¹ • (innerSL ℝ w).smulRight w

omit [CompleteSpace H] in
theorem lineProj_apply (w z : H) : lineProj w z = (⟪w,z⟫/‖w‖^2) • w := by
  change (‖w‖^2)⁻¹ • (⟪w,z⟫ • w) = _
  rw [smul_smul,div_eq_inv_mul]

omit [CompleteSpace H] in
theorem lineProj_bound (w : H) : ‖lineProj w‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro z
  rw [lineProj_apply,norm_smul,Real.norm_eq_abs,one_mul,abs_div,abs_of_nonneg (sq_nonneg ‖w‖)]
  by_cases h : w = 0
  · simp [h]
  have hp := norm_pos_iff.mpr h
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < ‖w‖^2)]
  nlinarith only [mul_le_mul_of_nonneg_right (abs_real_inner_le_norm w z) hp.le]

def steady (m n : ℝ) : H →L[ℝ] H := sector J - lineProj (J (contrast m n))

theorem chain_heat (hm : 0 < m) (hn : 0 < n) (hc : 0 < c) (ht : 0 < t) :
    (chain J m n hc).heat ht = steady J m n +
      Real.exp (-(t*rate m n c)) • lineProj (J (contrast m n)) := by
  let Q := chain J m n hc
  let w := contrast m n
  have hw : 0 < ‖w‖^2 := contrast_pos hm hn
  have hv : Q.heat ht (J w) = Real.exp (-(t*rate m n c)) • J w := by
    apply Q.exponential ht (rate_pos hm hn hc).le (x := w)
    intro y
    change c*(⟪w,w⟫ * ⟪w,y⟫) = _ * ⟪J w,J y⟫
    rw [J.inner_map_map,real_inner_self_eq_norm_sq]
    rw [show ‖w‖^2 = 1/m + 1/n from contrast_norm hm hn,rate,mul_assoc]
  ext z
  let u := ContinuousLinearMap.adjoint J.toContinuousLinearMap z
  let a := ⟪w,u⟫/‖w‖^2
  have hp : lineProj (J w) z = a • J w := by
    rw [lineProj_apply,J.norm_map]
    have hi : ⟪J w,z⟫ = ⟪w,u⟫ := (ContinuousLinearMap.adjoint_inner_right J.toContinuousLinearMap w z).symm
    rw [hi]
  have hz : Q.heat ht (z-sector J z) = 0 :=
    Q.heat_orthogonal ht (fun y => sector_orth J z y)
  have hu : Q.heat ht (J (u-a • w)) = J (u-a • w) := by
    have hi : ⟪w,u - a • w⟫ = 0 := by
      rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq]
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ hw.ne').symm
    have he : ∀ y, Q.B (u - a • w) y = 0 * ⟪Q.L (u - a • w),Q.L y⟫ := by
      intro y
      change c*(⟪w,u-a • w⟫*⟪w,y⟫) = _
      rw [hi,zero_mul,mul_zero,zero_mul]
    have hh := Q.exponential ht le_rfl he
    rw [mul_zero,neg_zero,Real.exp_zero,one_smul] at hh
    exact hh
  rw [map_sub] at hz
  rw [map_sub,map_smul,map_sub,map_smul,hv] at hu
  change Q.heat ht z = sector J z - lineProj (J w) z +
    Real.exp (-(t*rate m n c)) • lineProj (J w) z
  rw [hp,smul_comm,sub_eq_zero.mp hz]
  exact sub_eq_iff_eq_add.mp hu

end Pair
end BridgeSpectrum
