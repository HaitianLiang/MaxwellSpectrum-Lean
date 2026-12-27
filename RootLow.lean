import RootGraph

/-! Separation of distinct low weak modes by the comparison coordinates. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open BridgeSpectrum
open scoped RealInnerProductSpace

variable {D H : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {L : D →L[ℝ] H}
  {c δ b r s : ℝ} {x y : D}
  (C : Comparison L.toLinearMap (energy L) (completeForm n c) δ b)

theorem zero_if_unseen (hd : δ ≤ 1/8) (hx : energy L x ≤ 1/(4*b) * ‖L x‖^2)
    (hp : C.P x = 0) : x = 0 := by
  have hb := C.b0
  have he := C.projection_norm x (by norm_num : (0:ℝ) ≤ 1/2) hx
    (by apply le_of_eq; field_simp; ring)
  rw [hp,norm_zero] at he
  classical
  by_contra hn
  have h := (map_ne_zero_iff _ C.incl).mpr hn
  exact (not_lt_of_ge he) (mul_pos (by linarith) (norm_pos_iff.mpr h))

theorem orthogonal_mode (hx : WeakMode L r x) (hy : WeakMode L s y) (hrs : r ≠ s) :
    ⟪L x,L y⟫ = 0 ∧ ⟪x,y⟫ = 0 := by
  have hh := hy x
  rw [real_inner_comm,real_inner_comm (L x) (L y)] at hh
  have h : ⟪L x,L y⟫ = 0 := by
    apply (mul_eq_zero.mp (show (r-s)*⟪L x,L y⟫ = 0 by linarith [hx y])).resolve_left
    exact sub_ne_zero.mpr hrs
  exact ⟨h,by rw [hx y,h,mul_zero]⟩

theorem shared_read (hd : δ ≤ 1/8) (hx : WeakMode L r x) (hy : WeakMode L s y)
    (hr : r ≤ 1/(4*b)) (hs : s ≤ 1/(4*b)) (hn : x ≠ 0) (hp : C.P x = C.P y) : r = s := by
  by_contra he
  obtain ⟨h₁,h₂⟩ := orthogonal_mode hx hy he
  have h : energy L (x-y) ≤ 1/(4*b) * ‖L (x-y)‖^2 := by
    have ha : energy L x ≤ 1/(4*b)*‖L x‖^2 :=
      (mode_energy hx).trans_le (mul_le_mul_of_nonneg_right hr (sq_nonneg _))
    have hb : energy L y ≤ 1/(4*b)*‖L y‖^2 :=
      (mode_energy hy).trans_le (mul_le_mul_of_nonneg_right hs (sq_nonneg _))
    unfold energy at *
    rw [map_sub,norm_sub_sq_real,norm_sub_sq_real,h₁,h₂]
    linarith
  have hxy := sub_eq_zero.mp (zero_if_unseen C hd h (by rw [map_sub,hp,sub_self]))
  rw [← hxy,real_inner_self_eq_norm_sq] at h₂
  exact hn (norm_eq_zero.mp (sq_eq_zero_iff.mp h₂))

theorem zero_read (hc : 0 < c) (hy : WeakMode L 0 y) (i j : Fin n) :
    C.P y i = C.P y j := by
  have h := C.down y
  rw [mode_energy hy,zero_mul,mul_zero,completeForm] at h
  have he : (∑ k, ∑ l, (C.P y k - C.P y l)^2) ≤ 0 := by
    have hh := nonpos_of_mul_nonpos_right h hc
    linarith
  have h1 := single_le_sum (f := fun k => ∑ l, (C.P y k - C.P y l)^2)
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i)
  have h2 := single_le_sum (f := fun l => (C.P y i - C.P y l)^2)
    (fun _ _ => sq_nonneg _) (mem_univ j)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (h2.trans (h1.trans he)) (sq_nonneg _)))

theorem scale_mode (hx : WeakMode L r x) (a : ℝ) : WeakMode L r (a • x) := by
  intro z
  rw [map_smul,real_inner_smul_left,real_inner_smul_left,hx z]
  ring

theorem sub_mode (hx : WeakMode L r x) (hy : WeakMode L r y) : WeakMode L r (x-y) := by
  intro z
  rw [map_sub,inner_sub_left,inner_sub_left,hx z,hy z,mul_sub]

theorem nonconstant (hd : δ ≤ 1/8) (hc : 0 < c) (hy : WeakMode L 0 y) (hny : y ≠ 0)
    (hx : WeakMode L r x) (hnx : x ≠ 0) (hr : 0 < r) (hu : r ≤ 1/(4*b))
    (k : Fin n) : ∃ i j, C.P x i ≠ C.P x j := by
  have hy' : 0 ≤ 1/(4*b) := hr.le.trans hu
  have hk : C.P y k ≠ 0 := by
    intro h
    apply hny
    apply zero_if_unseen C hd
    · rw [mode_energy hy,zero_mul]; exact mul_nonneg hy' (sq_nonneg _)
    ext i
    rw [zero_read C hc hy i k,h]
    rfl
  by_contra! h
  apply hr.ne'
  apply shared_read C hd hx (scale_mode hy (C.P x k / C.P y k)) hu hy' hnx
  ext i
  rw [map_smul,PiLp.smul_apply,smul_eq_mul,h i k,zero_read C hc hy i k,div_mul_cancel₀ _ hk]

end Roots
end MaxwellNetwork
