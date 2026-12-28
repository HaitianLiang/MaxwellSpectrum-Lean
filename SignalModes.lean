import Signal

/-! Removing the stationary component without choosing an eigenbasis continuously in time. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal RealInnerProductSpace
namespace MaxwellNetwork.Roots
open BridgeSpectrum
variable {n : ℕ}

variable {D H : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {L : D →L[ℝ] H}
  {s rate : ℝ} (F : Modes L s n) (k : Fin n)

theorem split_low_signal (h : ∀ i : Fin n, i ≠ k → lowValue L i.val = rate)
    (a : Coeff n) :
    ∃ y : D, WeakMode L rate y ∧ BridgeSpectrum.combine F.v a = y + a k • F.v k := by
  let b : Coeff n := fun i => if i = k then 0 else a i
  refine ⟨BridgeSpectrum.combine F.v b,?_,?_⟩
  · intro z
    change ⟪∑ i, b i • F.v i,z⟫ = (1+rate)*⟪L (∑ i, b i • F.v i),L z⟫
    rw [map_sum,sum_inner,sum_inner,Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    by_cases hi : i = k
    · simp [b,hi]
    rw [map_smul,real_inner_smul_left,real_inner_smul_left,F.eigen i,h i hi,mul_left_comm]
  let c : Coeff n := fun i => if i = k then a k else 0
  have hbc : a = b+c := by
    ext i
    by_cases hi : i=k <;> simp [b,c,hi]
  have hc : BridgeSpectrum.combine F.v c = a k • F.v k := by
    change (∑ i, c i • F.v i) = _
    simp [c,ite_smul]
  exact (congrArg (BridgeSpectrum.combine F.v) hbc).trans (by rw [map_add,hc])

theorem positive_signal (h0 : lowValue L k.val = 0)
    (h : ∀ i : Fin n, i ≠ k → lowValue L i.val = rate)
    (hp : 0 < rate) {u : D} (hu : WeakMode L 0 u) (hn : L u ≠ 0)
    (hc : F.proj (L u) = L u) {z : H} (hz : ⟪L u,z⟫ = 0) (a : Coeff n) :
    ∃ y : D, WeakMode L rate y ∧ ‖L y - z‖ ≤ ‖L (BridgeSpectrum.combine F.v a) - z‖ := by
  have hv := F.eigen k
  rw [h0] at hv
  have hk : ⟪L (F.v k),z⟫ = 0 := by
    obtain ⟨w,hw,he⟩ := split_low_signal F k h (F.coeff (L u))
    rw [F.proj_eq,he,map_add,map_smul] at hc
    have ha := (orthogonal_mode hw hu hp.ne').1
    have hb := (orthogonal_mode hw hv hp.ne').1
    rw [← hc,inner_add_right,real_inner_smul_right,hb,real_inner_self_eq_norm_sq,
      mul_zero,add_zero] at ha
    have hw0 : L w = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp ha)
    rw [hw0,zero_add] at hc
    have hne : F.coeff (L u) k ≠ 0 := by
      intro he'
      rw [he', zero_smul] at hc
      exact hn hc.symm
    rw [← hc,real_inner_smul_left] at hz
    exact (mul_eq_zero.mp hz).resolve_left hne
  obtain ⟨y,hy,he⟩ := split_low_signal F k h a
  refine ⟨y,hy,?_⟩
  rw [he,map_add,map_smul, add_sub_right_comm]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_add_sq_real,real_inner_smul_right,inner_sub_left,
    (orthogonal_mode hy hv hp.ne').1,real_inner_comm (L (F.v k)) z,hk]
  linarith [sq_nonneg ‖a k • L (F.v k)‖]

theorem response_fit {E q m w : ℝ} (hmm : 0 ≤ m) (he : E ≤ q * m) (hm : E = m-w)
    (hp : 0 ≤ q) (hq : q ≤ 1/2) : E ≤ 2*q*w := by
  have h : m ≤ 2*w := by nlinarith [mul_le_mul_of_nonneg_right hq hmm]
  nlinarith [mul_le_mul_of_nonneg_left h hp]

end MaxwellNetwork.Roots
