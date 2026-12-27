import RootLow

/-! Low-eigenvalue rigidity under geometric permutation isometries of the form domain. -/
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

def Permutes : Prop :=
  ∀ σ : Equiv.Perm (Fin n), ∃ U : D ≃ₗᵢ[ℝ] D,
    (∀ x y, ⟪L (U x),L (U y)⟫ = ⟪L x,L y⟫) ∧
    ∀ x i, C.P (U x) i = C.P x (σ i)

theorem move_mode (hC : Permutes C) (hx : WeakMode L r x) (σ : Equiv.Perm (Fin n)) :
    ∃ y, WeakMode L r y ∧ ∀ i, C.P y i = C.P x (σ i) := by
  obtain ⟨U,hU,h⟩ := hC σ
  refine ⟨U x,?_,h x⟩
  intro z
  obtain ⟨w,rfl⟩ := U.surjective z
  rw [U.inner_map_map,hU,hx w]

theorem pair_permutation {i j p q : Fin n} (hij : i ≠ j) (hpq : p ≠ q) :
    ∃ σ : Equiv.Perm (Fin n), σ p = i ∧ σ q = j := by
  let τ := Equiv.swap p i
  have h : τ p = i := Equiv.swap_apply_left _ _
  have h' : i ≠ τ q := by rw [← h]; exact τ.injective.ne hpq
  exact ⟨τ.trans (Equiv.swap (τ q) j),by
    rw [Equiv.trans_apply,h,Equiv.swap_apply_of_ne_of_ne h' hij],
    by rw [Equiv.trans_apply,Equiv.swap_apply_left]⟩

theorem root_mode (hC : Permutes C) (hx : WeakMode L r x)
    {i j : Fin n} (h : C.P x i ≠ C.P x j) {p q : Fin n} (hpq : p ≠ q) :
    ∃ y, WeakMode L r y ∧ (∀ k, C.P y k = root p q k) ∧ y ≠ 0 := by
  obtain ⟨σ,hp,hq⟩ := pair_permutation (show i ≠ j by rintro rfl; exact h rfl) hpq
  obtain ⟨v,hv,ev⟩ := move_mode C hC hx σ
  obtain ⟨w,hw,ew⟩ := move_mode C hC hv (Equiv.swap p q)
  have hn : C.P v p - C.P v q ≠ 0 := by rw [ev,ev,hp,hq]; exact sub_ne_zero.mpr h
  let a := (C.P v p - C.P v q)⁻¹
  have he (k) : C.P (a • (v-w)) k = root p q k := by
    rw [map_smul,PiLp.smul_apply,smul_eq_mul,map_sub,PiLp.sub_apply,ew]
    by_cases hk : k = p
    · subst k
      rw [Equiv.swap_apply_left]
      simp [root,axis,hpq,a,hn]
    by_cases hk' : k = q
    · subst k
      rw [Equiv.swap_apply_right,← neg_sub, mul_neg]
      simp [a,hn,root,axis,hk]
    rw [Equiv.swap_apply_of_ne_of_ne hk hk']
    simp [axis,root,hk,hk']
  refine ⟨_,scale_mode (sub_mode hv hw) a,he,?_⟩
  intro ez
  have e := he p
  simp [ez,root,axis,hpq] at e

theorem one_positive_level (hd : δ ≤ 1/8) (hc : 0 < c) (hC : Permutes C)
    {z : D} (h0 : WeakMode L 0 z) (hz : z ≠ 0) (k : Fin n)
    (hx : WeakMode L r x) (hnx : x ≠ 0) (hr : 0 < r) (hu : r ≤ 1/(4*b))
    (hy : WeakMode L s y) (hny : y ≠ 0) (hs : 0 < s) (hv : s ≤ 1/(4*b)) : r = s := by
  obtain ⟨i,j,hi⟩ := nonconstant C hd hc h0 hz hx hnx hr hu k
  obtain ⟨p,q,hp⟩ := nonconstant C hd hc h0 hz hy hny hs hv k
  have hij : i ≠ j := by rintro rfl; exact hi rfl
  obtain ⟨a,ha,ea,na⟩ := root_mode C hC hx hi hij
  obtain ⟨b',hb,eb,_⟩ := root_mode C hC hy hp hij
  exact shared_read C hd ha hb hu hv na (by ext l; rw [ea,eb])

end Roots
end MaxwellNetwork
