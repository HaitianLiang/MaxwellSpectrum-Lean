import TwoTransitive

/-! Exact multiplicity and a quantitative gap above constants. -/
noncomputable section
open Filter Finset
open scoped Topology RealInnerProductSpace
namespace BridgeSpectrum
open MaxwellNetwork.Roots
variable {n : ℕ} {D H : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {L : D →L[ℝ] H}
  {b r s : ℝ}


def IsolatedCluster (L : D →L[ℝ] H) (n : ℕ) (q : ℝ) : Prop :=
  lowValue L 0 = 0 ∧ 0 < lowValue L 1 ∧ lowValue L 1 < q ∧
  (∀ i : Fin n, 0 < i.val → lowValue L i.val = lowValue L 1) ∧
  Module.finrank ℝ (weakSpace L (lowValue L 1)) = n-1 ∧
  ∃ F : Modes L (lowValue L 1) n,
    (∀ x ∈ rest L F.v, x ≠ 0 → q*‖L x‖^2 < energy L x) ∧
    (∀ (t : ℝ) (x : D), WeakMode L t x → t ≤ q → F.proj (L x) = L x)

namespace Observation
variable (C : Observation L (Coeff n) b) (F : Modes L s n) {d : ℝ}
include C F in
theorem count (hs : s ≤ 1/(4*b))
    (k : Fin n) (h0 : lowValue L k.val = 0) (hr : 0 < r) (hu : r ≤ 1/(4*b))
    (hall : ∀ j : Fin n, j ≠ k → lowValue L j.val = r) :
    Module.finrank ℝ (weakSpace L r) = n - 1 := by
  let Q := (combine F.v).comp (LinearMap.ker (skip k)).subtype
  have hi : Function.Injective Q := (combine_inj F.orth).comp Subtype.val_injective
  have he : weakSpace L r = LinearMap.range Q := by
    ext x
    constructor
    · intro hx
      change WeakMode L r x at hx
      have hz := F.eigen k
      rw [h0] at hz
      have ha : F.coeff (L x) ∈ LinearMap.ker (skip k) :=
        (orthogonal_mode hz hx hr.ne).1
      refine ⟨⟨F.coeff (L x),ha⟩,C.incl ?_⟩
      change L (combine F.v (F.coeff (L x))) = L x
      rw [← F.proj_eq]
      exact F.exhaustion (fun _ ha hn => C.high F ha hn hs) hx hu
    · rintro ⟨a,rfl⟩
      have hk : a.val k = 0 := a.property
      intro y
      change ⟪∑ i, a.val i • F.v i,y⟫ = (1+r)*⟪L (∑ i, a.val i • F.v i), L y⟫
      rw [map_sum,sum_inner,sum_inner,Finset.mul_sum]
      apply sum_congr rfl
      intro j _
      by_cases hj : j = k
      · subst j; simp [hk]
      rw [map_smul,real_inner_smul_left,real_inner_smul_left,F.eigen j,hall j hj]
      ring
  rw [he,LinearMap.finrank_range_of_inj hi,skip_dim]


theorem zero (z : D) (hz : ‖L z‖ = 1) (he : energy L z = 0) : lowValue L 0 = 0 := by
  have ho : Ortho L (fun _ : Fin 1 => z) := by
    intro i j
    rw [if_pos (Subsingleton.elim i j),real_inner_self_eq_norm_sq,hz,one_pow]
  have h := diagonal_trial (r := 0) le_rfl ho
    (fun i j hij => (hij (Subsingleton.elim i j)).elim) (fun _ => he.le)
  exact le_antisymm (level_le h) (level_nonneg ⟨_,h⟩)

theorem drift (x z : D) (hp : WeakMode L 0 z) (a : ℝ) :
    energy L (x - a • z) = energy L x := by
  have h := hp x
  rw [real_inner_comm,real_inner_comm (L x)] at h
  have h' := mode_energy hp
  unfold energy at *
  rw [map_sub,map_smul,norm_sub_sq_real,norm_sub_sq_real,
    real_inner_smul_right,real_inner_smul_right,norm_smul,norm_smul]
  nlinarith only [congrArg (fun u : ℝ => a*u) h,congrArg (fun u : ℝ => ‖a‖^2*u) h']

include C in
theorem spread (k i : Fin n) (hne : i ≠ k) (h0 : lowValue L k.val = 0)
    {t : ℝ} (hp : ∀ j, (C.P (F.v i) j-C.P (F.v i) k)^2 ≤ t)
    (hz : ∀ j, C.P (F.v k) j = C.P (F.v k) k) :
    1 ≤ b*(t + lowValue L i.val) := by
  let z := F.v k
  let x := F.v i
  have he : WeakMode L 0 z := h0 ▸ F.eigen k
  have hn : C.P z k ≠ 0 := by
    intro h
    have hz' : C.P z = 0 := funext fun j => (hz j).trans h
    have ht := C.fast z
    rw [hz',norm_zero,mode_energy he,show ‖L z‖^2 = 1 from F.normalized k] at ht
    norm_num at ht
  let a := C.P x k / C.P z k
  have ht : 0 ≤ t := (sq_nonneg _).trans (hp k)
  have hu : ‖C.P (x-a • z)‖ ≤ Real.sqrt t := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg t)).mpr
    intro j
    rw [map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,show C.P z j = C.P z k from hz j,
      show a * C.P z k = C.P x k from div_mul_cancel₀ _ hn]
    apply Real.le_sqrt_of_sq_le
    rw [Real.norm_eq_abs,sq_abs]
    exact hp j
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hu 2
  rw [Real.sq_sqrt ht] at hsq
  have hmass : 1 ≤ ‖L (x-a • z)‖^2 := by
    rw [map_sub,map_smul,norm_sub_sq_real,real_inner_smul_right,
      show ⟪L x,L z⟫ = 0 from (F.orth i k).trans (if_neg hne),
      show ‖L x‖^2 = 1 from F.normalized i]
    nlinarith [sq_nonneg ‖a • L z‖]
  apply (hmass.trans (C.fast _)).trans
  rw [drift _ _ he,show energy L x = lowValue L i.val by
    unfold x; rw [mode_energy (F.eigen i),F.normalized,mul_one]]
  exact mul_le_mul_of_nonneg_left (add_le_add_right hsq _) C.b0.le

include C in
theorem reduction [CompleteSpace D] (hn : 2 ≤ n)
    (hc : ∀ x, 0 ≤ energy L x) (z : D) (hz : ‖L z‖ = 1) (he : energy L z = 0)
    (ha : DoubleAction L C.P)
    (hd : ∀ (x : D) (i j : Fin n), (C.P x i-C.P x j)^2 ≤ d*energy L x)
    (ht : s ∈ bounds L.toLinearMap (energy L) n) (hs : s < 1/(4*b)) :
    IsolatedCluster L n (1/(4*b)) ∧ 1 ≤ b*(d+1)*lowValue L 1 ∧ lowValue L 1 ≤ s := by
  have hb := C.b0
  have hsmall := (lt_div_iff₀ (by positivity : 0 < 4*b)).mp hs
  obtain ⟨F⟩ := C.build_modes hc (by nlinarith) ht n le_rfl
  let k : Fin n := ⟨0,by omega⟩
  let l : Fin n := ⟨1,by omega⟩
  have h0 : lowValue L k.val = 0 := zero z hz he
  have hx (j : Fin n) : C.P (F.v k) j = C.P (F.v k) k := by
    have h := hd (F.v k) j k
    rw [mode_energy (F.eigen k),h0] at h
    nlinarith [sq_nonneg (C.P (F.v k) j-C.P (F.v k) k)]
  have hne : l ≠ k := by simp [k,l]
  obtain ⟨u,v,hm⟩ := C.diagonal F hs.le hn ha
  have ev (i : Fin n) (hi : i ≠ k) : lowValue L i.val = u-v := by
    by_contra hf
    have hx' (j : Fin n) : C.P (F.v i) j = C.P (F.v i) k := by
      have e (a : Fin n) := hm (C.P (F.v i)) a
      have em := C.apply_matrix F hs.le ((F.cap i).trans hs.le) (F.eigen i)
      simp only [em,Pi.smul_apply,smul_eq_mul] at e
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show (lowValue L i.val-(u-v))*
        (C.P (F.v i) j-C.P (F.v i) k) = 0 by linarith [e j,e k])).resolve_left
      exact sub_ne_zero.mpr hf
    have w := C.spread F k i hi h0 (t := 0) (by intro j; simp [hx' j]) hx
    nlinarith [mul_le_mul_of_nonneg_left (F.cap i) hb.le]
  have hall (i : Fin n) (hi : i ≠ k) : lowValue L i.val = lowValue L 1 :=
    (ev i hi).trans (ev l hne).symm
  have hlow : 1 ≤ b*(d+1)*lowValue L 1 := by
    have w := C.spread F k l hne h0 (t := d*lowValue L l.val) (by
      intro j; have y := hd (F.v l) j k
      rwa [mode_energy (F.eigen l),F.normalized,mul_one] at y) hx
    change 1 ≤ b*(d+1)*lowValue L l.val
    linarith
  have hpos : 0 < lowValue L 1 := by
    have w := hc (F.v l)
    rw [mode_energy (F.eigen l),F.normalized,mul_one] at w
    exact lt_of_le_of_ne w (by intro h; change 0 = lowValue L 1 at h; rw [← h] at hlow; linarith)
  have hu : lowValue L 1 ≤ s := F.cap l
  have hh := hu.trans_lt hs
  refine ⟨⟨h0,hpos,hh,?_,C.count F hs.le k h0 hpos hh.le hall,?_⟩,hlow,hu⟩
  · intro i hi; apply hall; intro h; subst i; exact (lt_irrefl 0 hi)
  · let G : Modes L (lowValue L 1) n :=
      ⟨F.v,F.orth,F.eigen,fun i => by
        by_cases h : i = k
        · rw [h,h0]; exact hpos.le
        exact (hall i h).le,F.tail⟩
    have highG : ∀ x ∈ rest L G.v, x ≠ 0 → 1/(4*b)*‖L x‖^2 < energy L x :=
      fun _ hx hn' => C.high G hx hn' hh.le
    exact ⟨G, highG,fun _ _ he' hu' => G.exhaustion highG he' hu'⟩
end Observation
end BridgeSpectrum
