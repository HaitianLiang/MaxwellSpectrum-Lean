import Attainment

/-! Constructing the full low eigenspace, one minimizing vector at a time. -/
noncomputable section
open scoped RealInnerProductSpace
namespace BridgeSpectrum

variable {D H K : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [NormedSpace ℝ K]
  {L : D →L[ℝ] H} {n k : ℕ} {r s δ b : ℝ} {g : K → ℝ}

/-- Physical orthogonal complement in form coordinates. -/
def rest (L : D →L[ℝ] H) (v : Fin n → D) : Submodule ℝ D where
  carrier := {x | ∀ i, ⟪L (v i),L x⟫ = 0}
  add_mem' := by
    intro x y hx hy i
    rw [map_add,inner_add_right,hx i,hy i,add_zero]
  zero_mem' := by simp
  smul_mem' := by
    intro t x hx i
    rw [map_smul,real_inner_smul_right,hx i,mul_zero]

theorem rest_closed (L : D →L[ℝ] H) (v : Fin n → D) :
    IsClosed (rest L v : Set D) := by
  change IsClosed {x | ∀ i, ⟪L (v i),L x⟫ = 0}
  rw [Set.setOf_forall]
  exact isClosed_iInter fun i =>
    isClosed_eq (continuous_const.inner L.continuous) continuous_const

theorem trial_meets_rest (v : Fin n → D) (hk : n < k)
    (hr : r ∈ bounds L.toLinearMap (energy L) k) :
    ∃ x ∈ rest L v, x ≠ 0 ∧ energy L x ≤ r*‖L x‖^2 := by
  obtain ⟨_,U,hu,hU⟩ := hr
  let R : Coeff k →ₗ[ℝ] Coeff n :=
    { toFun := fun x i => ⟪L (v i),L (U x)⟫
      map_add' := by intros; ext i; simp [inner_add_right]
      map_smul' := by intros; ext i; simp [real_inner_smul_right] }
  have hn : ¬ Function.Injective R := by
    intro hi
    have h := LinearMap.finrank_le_finrank_of_injective hi
    simp only [Coeff,Module.finrank_fin_fun] at h
    exact (not_le_of_gt hk) h
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot'] at hn
  push_neg at hn
  obtain ⟨x,hx,hx0⟩ := hn
  refine ⟨U x,fun i => congrFun hx i,?_,hU x⟩
  exact (map_ne_zero_iff U hu).mpr hx0

def combine (v : Fin n → D) : Coeff n →ₗ[ℝ] D where
  toFun := fun a => ∑ i, a i • v i
  map_add' := by intros; simp [add_smul,Finset.sum_add_distrib]
  map_smul' := by intros; simp [Finset.smul_sum,mul_smul]

def Ortho (L : D →L[ℝ] H) (v : Fin n → D) : Prop :=
  ∀ i j, ⟪L (v i),L (v j)⟫ = if i = j then 1 else 0

theorem combine_coeff {v : Fin n → D} (h : Ortho L v) (a : Coeff n) (i : Fin n) :
    ⟪L (v i),L (combine v a)⟫ = a i := by
  change ⟪L (v i),L (∑ j, a j • v j)⟫ = a i
  simp [map_sum,inner_sum,real_inner_smul_right,h i]

theorem combine_mass {v : Fin n → D} (h : Ortho L v) (a : Coeff n) :
    ‖L (combine v a)‖^2 = ∑ i, (a i)^2 := by
  rw [← real_inner_self_eq_norm_sq]
  conv_lhs => lhs; change L (∑ i, a i • v i)
  rw [map_sum,sum_inner]
  simp only [map_smul,real_inner_smul_left,combine_coeff h, sq]

theorem diagonal_trial {v : Fin n → D} (hr : 0 ≤ r)
    (h : Ortho L v) (ho : ∀ i j, i ≠ j → ⟪v i,v j⟫ = 0)
    (he : ∀ i, energy L (v i) ≤ r) :
    r ∈ bounds L.toLinearMap (energy L) n := by
  refine ⟨hr,combine v, ?_,?_⟩
  · intro x y hxy
    ext i
    rw [← combine_coeff h x i,← combine_coeff h y i,hxy]
  intro a
  have hrow (i : Fin n) : ⟪v i,combine v a⟫ = a i * ‖v i‖^2 := by
    change ⟪v i,∑ j, a j • v j⟫ = _
    rw [inner_sum,Finset.sum_eq_single i]
    · rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
    · intro j _ hj
      rw [real_inner_smul_right,ho i j (Ne.symm hj),mul_zero]
    · simp
  have hnorm : ‖combine v a‖^2 = ∑ i, (a i)^2 * ‖v i‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => lhs; change ∑ i, a i • v i
    rw [sum_inner]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_left,hrow]; ring
  change energy L (combine v a) ≤ r*‖L (combine v a)‖^2
  unfold energy
  rw [hnorm,combine_mass h,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hi := h i i
  rw [real_inner_self_eq_norm_sq,if_pos rfl] at hi
  have hq := he i
  unfold energy at hq
  rw [hi] at hq
  nlinarith [mul_le_mul_of_nonneg_left hq (sq_nonneg (a i))]

theorem extend_mode {v : Fin n → D} (ho : Ortho L v)
    (hev : ∀ i, ∃ a, WeakMode L a (v i))
    {x : D} (hx : x ∈ rest L v)
    (hre : ∀ y ∈ rest L v, ⟪x,y⟫ = (1+r)*⟪L x,L y⟫) :
    WeakMode L r x := by
  intro y
  let a : Coeff n := fun i => ⟪L (v i),L y⟫
  have hy : y - combine v a ∈ rest L v := by
    intro i
    rw [map_sub,inner_sub_right,combine_coeff ho]
    exact sub_self _
  have ht := hre _ hy
  rw [map_sub,inner_sub_right,inner_sub_right] at ht
  have hz (i : Fin n) : ⟪x,v i⟫ = 0 := by
    obtain ⟨c,hc⟩ := hev i
    rw [real_inner_comm,hc x,hx i,mul_zero]
  have hs : ⟪x,combine v a⟫ = 0 := by
    change ⟪x,∑ i, a i • v i⟫ = 0
    simp [inner_sum,real_inner_smul_right,hz]
  have hm : ⟪L x,L (combine v a)⟫ = 0 := by
    change ⟪L x,L (∑ i, a i • v i)⟫ = 0
    rw [real_inner_comm,map_sum,sum_inner]
    simp only [map_smul,real_inner_smul_left,hx _,mul_zero,Finset.sum_const_zero]
  simpa [hs,hm] using ht


def lowValue (L : D →L[ℝ] H) (i : ℕ) : ℝ :=
  level L.toLinearMap (energy L) (i+1)

/-- A finite family of modes, already at the variational levels. -/
structure Modes (L : D →L[ℝ] H) (s : ℝ) (n : ℕ) where
  v : Fin n → D
  orth : Ortho L v
  eigen : ∀ i, WeakMode L (lowValue L i.val) (v i)
  cap : ∀ i : Fin n, lowValue L i.val ≤ s
  tail : ∀ x ∈ rest L v, ∀ i : Fin n, lowValue L i.val * ‖L x‖^2 ≤ energy L x

namespace Modes

variable (F : Modes L s n)

theorem normalized (i : Fin n) : ‖L (F.v i)‖^2 = 1 := by
  rw [← real_inner_self_eq_norm_sq,F.orth,if_pos rfl]

theorem orth_extend {x : D} (hx : x ∈ rest L F.v) (hn : ‖L x‖ = 1) :
    Ortho L (Fin.snoc (α := fun _ => D) F.v x) := by
  intro i j
  refine Fin.lastCases ?_ (fun a => ?_) i <;> refine Fin.lastCases ?_ (fun b => ?_) j
  · simp [real_inner_self_eq_norm_sq,hn]
  · rw [Fin.snoc_last,Fin.snoc_castSucc,real_inner_comm,hx b,if_neg (Fin.castSucc_ne_last b).symm]
  · rw [Fin.snoc_last,Fin.snoc_castSucc,hx a,if_neg (Fin.castSucc_ne_last a)]
  · simp [F.orth a b]

theorem trial_extend {x : D} (hx : x ∈ rest L F.v) (hn : ‖L x‖ = 1)
    (he : energy L x ≤ r) (hr : 0 ≤ r) (ha : ∀ i : Fin n, lowValue L i.val ≤ r) :
    r ∈ bounds L.toLinearMap (energy L) (n+1) := by
  apply diagonal_trial hr (F.orth_extend hx hn)
  · intro i j
    refine Fin.lastCases ?_ (fun a => ?_) i <;> refine Fin.lastCases ?_ (fun b => ?_) j
    · simp
    · intro _
      rw [Fin.snoc_last,Fin.snoc_castSucc,real_inner_comm,F.eigen b x,hx b,mul_zero]
    · intro _
      rw [Fin.snoc_last,Fin.snoc_castSucc,F.eigen a x,hx a,mul_zero]
    · intro hab
      have hh : a ≠ b := fun h => hab (congrArg Fin.castSucc h)
      rw [Fin.snoc_castSucc,Fin.snoc_castSucc,F.eigen a _,F.orth,if_neg hh,mul_zero]
  · intro i
    refine Fin.lastCases ?_ (fun a => ?_) i
    · rw [Fin.snoc_last]; exact he
    · rw [Fin.snoc_castSucc,mode_energy (F.eigen a),F.normalized,mul_one]
      exact ha a

theorem at_minimum (hL : Function.Injective L)
    {x : D} (hx : x ∈ rest L F.v) (hn : ‖L x‖ = 1)
    (he : energy L x = r) (hr : 0 ≤ r)
    (hm : ∀ y ∈ rest L F.v, r * ‖L y‖^2 ≤ energy L y) :
    lowValue L n = r := by
  have ha (i : Fin n) : lowValue L i.val ≤ r := by
    simpa [he,hn] using F.tail x hx i
  have htrial := F.trial_extend hx hn he.le hr ha
  refine le_antisymm (level_le htrial) (le_csInf ⟨_,htrial⟩ ?_)
  intro u hu
  obtain ⟨z,hz,hz0,hze⟩ := trial_meets_rest F.v (Nat.lt_succ_self n) hu
  have hpos : 0 < ‖L z‖ := norm_pos_iff.mpr ((map_ne_zero_iff L hL).mpr hz0)
  exact le_of_mul_le_mul_right ((hm z hz).trans hze) (by positivity : 0 < ‖L z‖^2)

include F in
theorem advance [CompleteSpace D] [FiniteDimensional ℝ K]
    (C : Comparison L.toLinearMap (energy L) g δ b)
    (hc : ∀ x, 0 ≤ energy L x) (hd : δ ≤ 1/8)
    (hs : b*s ≤ 1/4) (hk : n < k)
    (htrial : s ∈ bounds L.toLinearMap (energy L) k) :
    Nonempty (Modes L s (n+1)) := by
  let W := rest L F.v
  have hL : Function.Injective L := C.incl
  obtain ⟨y,hy,hy0,hys⟩ := trial_meets_rest F.v hk htrial
  have hne : (shell L W).Nonempty := ⟨_,shell_normalize hL hy hy0⟩
  let r := sInf (shell L W)
  have hm : ∀ z ∈ W, r*‖L z‖^2 ≤ energy L z := fun _ hz => shell_bound hL hc hz
  have hrs : r ≤ s := by
    have hpos : 0 < ‖L y‖ := norm_pos_iff.mpr ((map_ne_zero_iff L hL).mpr hy0)
    exact le_of_mul_le_mul_right ((hm y hy).trans hys) (by positivity : 0 < ‖L y‖^2)
  have hsmall := (mul_le_mul_of_nonneg_left hrs C.b0.le).trans hs
  obtain ⟨x,hx,hn,he⟩ := attain C hc hd (rest_closed L F.v) hne hsmall
  change energy L x = r at he
  have hr : 0 ≤ r := he ▸ hc x
  have hv := F.at_minimum hL hx hn he hr hm
  have hweak : WeakMode L r x :=
    extend_mode F.orth (fun i => ⟨_,F.eigen i⟩) hx
      (restricted_mode hm hx (by simp [he,hn]))
  refine ⟨⟨Fin.snoc (α := fun _ => D) F.v x,F.orth_extend hx hn,?_,?_,?_⟩⟩
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_last,Fin.val_last,hv]
      exact hweak
    · rw [Fin.snoc_castSucc]
      exact F.eigen j
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.val_last,hv]
      exact hrs
    · exact F.cap j
  · intro z hz i
    have hz' : z ∈ W := by
      intro j
      simpa using hz j.castSucc
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.val_last,hv]
      exact hm z hz'
    · exact F.tail z hz' j

theorem exclusion [FiniteDimensional ℝ K]
    (C : Comparison L.toLinearMap (energy L) g δ b)
    (hd : δ ≤ 1/8) (hs : s ≤ 1/(4*b)) (hdim : Module.finrank ℝ K = n)
    {x : D} (hx : x ∈ rest L F.v) (hn : x ≠ 0) :
    (1/(4*b))*‖L x‖^2 < energy L x := by
  by_contra! he
  have hL : Function.Injective L := C.incl
  have ht := shell_normalize hL hx hn
  obtain ⟨u,hu,hnorm,hq⟩ := ht
  have hpos : 0 < ‖L x‖ := norm_pos_iff.mpr ((map_ne_zero_iff L hL).mpr hn)
  have hupp := (div_le_iff₀ (by positivity : 0 < ‖L x‖^2)).mpr he
  have hb := C.b0
  have htrial := F.trial_extend hu hnorm (hq.le.trans hupp) (by positivity)
    (fun i => (F.cap i).trans hs)
  have h := C.no_extra (by linarith) htrial le_rfl
  omega

end Modes

theorem build_modes [CompleteSpace D] [FiniteDimensional ℝ K]
    (C : Comparison L.toLinearMap (energy L) g δ b)
    (hc : ∀ x, 0 ≤ energy L x) (hd : δ ≤ 1/8)
    (hs : b*s ≤ 1/4) (htrial : s ∈ bounds L.toLinearMap (energy L) k)
    (n : ℕ) (hn : n ≤ k) : Nonempty (Modes L s n) := by
  induction n with
  | zero =>
    exact ⟨⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
            fun i => Fin.elim0 i,fun _ _ i => Fin.elim0 i⟩⟩
  | succ n ih =>
    obtain ⟨F⟩ := ih (by omega)
    exact F.advance C hc hd hs hn htrial

end BridgeSpectrum
