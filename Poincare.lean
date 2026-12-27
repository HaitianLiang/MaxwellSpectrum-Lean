import Slow

/-! Identification of the second min--max level with the optimal Poincaré
rate. Constants are represented by a nonzero null mode. -/
noncomputable section
open Filter
open scoped Topology RealInnerProductSpace
namespace BridgeSpectrum
variable {D H : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {L : D →L[ℝ] H} {e : D} {r : ℝ}

def centered (L : D →L[ℝ] H) (e x : D) : D :=
  x - (⟪L e,L x⟫ / ‖L e‖^2) • e

def variance (L : D →L[ℝ] H) (e x : D) : ℝ := ‖L (centered L e x)‖^2

def rates (L : D →L[ℝ] H) (e : D) : Set ℝ :=
  {s | ∀ x, s * variance L e x ≤ energy L x}

theorem center_orth (hne : L e ≠ 0) (x : D) : ⟪L e,L (centered L e x)⟫ = 0 := by
  rw [centered,map_sub,map_smul,inner_sub_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hne))]
  exact sub_self _

theorem center_energy (he : WeakMode L 0 e) (x : D) :
    energy L (centered L e x) = energy L x := by
  have h1 := he e
  have h2 := he x
  simp only [add_zero,one_mul,real_inner_self_eq_norm_sq] at h1 h2
  let a := ⟪L e,L x⟫ / ‖L e‖^2
  change energy L (x-a • e) = _
  rw [energy,energy,map_sub,map_smul,norm_sub_sq_real,norm_sub_sq_real,
    real_inner_comm (a • e),real_inner_comm (a • L e),real_inner_smul_left,real_inner_smul_left,
    norm_smul,norm_smul,mul_pow,mul_pow,h1,h2]
  ring

theorem orthogonal_gap (hi : Function.Injective L) (hq : ∀ x, 0 ≤ energy L x)
    (he : WeakMode L 0 e) (hne : L e ≠ 0) (h0 : lowValue L 0 = 0)
    {x : D} (hx : ⟪L e,L x⟫ = 0) : lowValue L 1 * ‖L x‖^2 ≤ energy L x := by
  let v := fun _ : Fin 1 => ‖L e‖⁻¹ • e
  have hn := norm_pos_iff.mpr hne
  have hv : Ortho L v := by
    intro i j
    rw [if_pos (Subsingleton.elim i j)]
    change ⟪L (‖L e‖⁻¹ • e),L (‖L e‖⁻¹ • e)⟫ = _
    rw [map_smul,real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),
      inv_mul_cancel₀ hn.ne',one_pow]
  have he' (i : Fin 1) : WeakMode L (lowValue L i.val) (v i) := by
    intro y
    rw [Subsingleton.elim i 0]
    change ⟪‖L e‖⁻¹ • e,y⟫ = (1+lowValue L 0)*⟪L (‖L e‖⁻¹ • e),L y⟫
    rw [h0,real_inner_smul_left,map_smul,real_inner_smul_left,he y,add_zero,one_mul,one_mul]
  have hz (i : Fin 1) : lowValue L i.val = 0 := by rw [Subsingleton.elim i 0]; exact h0
  let F : Modes L 0 1 := ⟨v,hv,he',fun i => (hz i).le,
    fun y _ i => by rw [hz,zero_mul]; exact hq y⟩
  by_cases h : x = 0
  · rw [h,map_zero,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero]; exact hq _
  have hp := norm_pos_iff.mpr ((map_ne_zero_iff L hi).mpr h)
  have hr : x ∈ rest L F.v := by
    intro i
    change ⟪L (‖L e‖⁻¹ • e),L x⟫ = 0
    rw [map_smul,real_inner_smul_left,hx,mul_zero]
  obtain ⟨y,hy,hy1,hye⟩ := shell_normalize hi hr h
  have hy0 := hq y
  have ht := F.trial_extend hy hy1 le_rfl hy0 (fun i => (hz i).le.trans hy0)
  apply (le_div_iff₀ (pow_pos hp 2)).mp
  rw [← hye]
  exact level_le ht

theorem poincare (hi : Function.Injective L) (hq : ∀ x, 0 ≤ energy L x)
    (he : WeakMode L 0 e) (hne : L e ≠ 0) (h0 : lowValue L 0 = 0) :
    lowValue L 1 ∈ rates L e := by
  intro x
  have h := orthogonal_gap hi hq he hne h0 (center_orth hne x)
  rw [center_energy he] at h
  exact h

theorem disjoint_modes {x y : D} {s : ℝ} (hx : WeakMode L r x) (hy : WeakMode L s y)
    (hrs : r ≠ s) : ⟪L x,L y⟫ = 0 := by
  have h := hy x
  rw [real_inner_comm,real_inner_comm (L x),hx] at h
  exact (mul_eq_zero.mp (by linarith : (r-s)*⟪L x,L y⟫ = 0)).resolve_left (sub_ne_zero.mpr hrs)

theorem optimal (hi : Function.Injective L) (hq : ∀ x, 0 ≤ energy L x)
    (he : WeakMode L 0 e) (hne : L e ≠ 0) (h0 : lowValue L 0 = 0)
    (hp : 0 < lowValue L 1) {v : D} (hv : WeakMode L (lowValue L 1) v)
    (hn : ‖L v‖^2 = 1) :
    IsGreatest (rates L e) (lowValue L 1) ∧
      variance L e v = 1 ∧ energy L v = lowValue L 1 := by
  have hh := disjoint_modes he hv hp.ne
  have h1 : variance L e v = 1 := by simp only [variance,centered,hh,zero_div,zero_smul,sub_zero,hn]
  have h2 := mode_energy hv
  rw [hn,mul_one] at h2
  refine ⟨⟨poincare hi hq he hne h0,?_⟩,h1,h2⟩
  intro a ha
  have h := ha v
  rwa [h1,mul_one,h2] at h



namespace Pair
variable [CompleteSpace D] [CompleteSpace H] {m n c δ b : ℝ}

theorem local_optimal (Q : Local L m n c δ b)
    (hL : ∀ x, 0 ≤ energy L x) (hm : 0 < m) (hn : 0 < n) (hc : 0 < c)
    (hd : δ ≤ 1/8) (hb : b*rate m n c ≤ 1/64) :
    0 < lowValue L 1 ∧ IsGreatest (rates L Q.one) (lowValue L 1) ∧
      ∃ v, WeakMode L (lowValue L 1) v ∧ BridgeSpectrum.variance L Q.one v = 1 ∧
        energy L v = lowValue L 1 ∧
        ∀ w, WeakMode L (lowValue L 1) w → ∃ a : ℝ, w = a • v := by
  obtain ⟨⟨B⟩,h0,hp⟩ := pair_band (Q.comparison hm hn) hL hm hn hc hd hb
  let F := B.family
  have hne : L Q.one ≠ 0 := by
    rw [Q.constant]
    intro hz
    have h : coords m n 1 1 = 0 := Q.J.injective (hz.trans (map_zero _).symm)
    have ht : Real.sqrt m * 1 = 0 := congrArg (fun x : Vertices 2 => x 0) h
    exact (by positivity : Real.sqrt m * 1 ≠ 0) ht
  have hv : WeakMode L (lowValue L 1) (F.v 1) := F.eigen 1
  obtain ⟨hg,hv1,hv2⟩ := optimal Q.injective hL Q.null hne h0 hp hv (F.normalized 1)
  refine ⟨hp,hg,F.v 1,hv,hv1,hv2,?_⟩
  intro w hw
  have hh := B.captures hw ((F.cap 1).trans B.below.le)
  have hc₀ : F.coeff (L w) 0 = 0 :=
    disjoint_modes (F.eigen 0) hw (by change lowValue L 0 ≠ lowValue L 1; linarith)
  refine ⟨F.coeff (L w) 1,Q.injective ?_⟩
  change F.proj (L w) = L w at hh
  rw [F.proj_eq] at hh
  change L (∑ i, F.coeff (L w) i • F.v i) = L w at hh
  rw [Fin.sum_univ_two,hc₀,zero_smul,zero_add] at hh
  exact hh.symm

end Pair
end BridgeSpectrum
