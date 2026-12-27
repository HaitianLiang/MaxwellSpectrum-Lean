import RootSymmetry

/-! Exact dimension of the full weak eigenspace under the symmetric comparison assumptions. -/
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

def weakSpace (L : D →L[ℝ] H) (r : ℝ) : Submodule ℝ D where
  carrier := {x | WeakMode L r x}
  zero_mem' := by intro y; simp
  add_mem' := by
    intro x y hx hy z
    rw [map_add,inner_add_left,inner_add_left,hx z,hy z,mul_add]
  smul_mem' := fun a _ hx => scale_mode hx a

def skip (k : Fin n) : Coeff n →ₗ[ℝ] ℝ := LinearMap.proj k

theorem skip_dim (k : Fin n) : Module.finrank ℝ (LinearMap.ker (skip k)) = n-1 := by
  have h : Function.Surjective (skip k) := fun x => ⟨fun _ => x,rfl⟩
  have he := (skip k).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr h,finrank_top,Module.finrank_self] at he
  rw [show Module.finrank ℝ (Coeff n) = n by simp [Coeff]] at he
  exact Nat.eq_sub_of_add_eq (by rw [add_comm]; exact he)

theorem combine_inj {v : Fin n → D} (h : Ortho L v) : Function.Injective (combine v) := by
  intro a b he
  funext i
  rw [← combine_coeff h a i,← combine_coeff h b i,he]

theorem count_modes [CompleteSpace H] (B : Band L C.J n δ b (n*c))
    (k : Fin n) (h0 : lowValue L k.val = 0) (hr : 0 < r) (hu : r ≤ 1/(4*b))
    (hall : ∀ j : Fin n, j ≠ k → lowValue L j.val = r) :
    Module.finrank ℝ (weakSpace L r) = n - 1 := by
  let F := B.family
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
      exact B.captures hx hu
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

theorem exact_multiplicity [CompleteSpace D] [CompleteSpace H]
    (hq : ∀ x, 0 ≤ energy L x) (hc : 0 < c) (hn : 2 ≤ n)
    (hd : δ ≤ 1/8) (hb : b*(n*c) ≤ 1/64) (hp : Permutes C) :
    0 < lowValue L 1 ∧
    (∀ j : Fin n, 0 < j.val → lowValue L j.val = lowValue L 1) ∧
    Module.finrank ℝ (weakSpace L (lowValue L 1)) = n - 1 ∧
    (∀ r x, WeakMode L r x → x ≠ 0 → 0 < r → r ≤ 1/(4*b) → r = lowValue L 1) := by
  obtain ⟨B,h0,hpos,he⟩ := complete_band C hq hc hn hd hb
  let i : Fin n := ⟨0,by omega⟩
  let k : Fin n := ⟨1,hn⟩
  have hz : WeakMode L 0 (B.family.v i) := by rw [← h0]; exact he i
  have hne (j : Fin n) : B.family.v j ≠ 0 := by
    intro h
    have h' := B.family.normalized j
    simp [h] at h'
  have hu (j : Fin n) : lowValue L j.val ≤ 1/(4*b) := (B.family.cap j).trans B.below.le
  have h1 : 0 < lowValue L 1 := hpos k (by exact Nat.zero_lt_one)
  have hh (r : ℝ) (x : D) (hx : WeakMode L r x) (hnx : x ≠ 0) (hr : 0 < r)
      (h : r ≤ 1/(4*b)) : r = lowValue L 1 :=
    one_positive_level C hd hc hp hz (hne i) i hx hnx hr h (he k) (hne k) h1 (hu k)
  have hall (j : Fin n) (hj : 0 < j.val) : lowValue L j.val = lowValue L 1 :=
    hh _ _ (he j) (hne j) (hpos j hj) (hu j)
  refine ⟨h1,hall,count_modes C B i h0 h1 (hu k) ?_,hh⟩
  intro j hj
  exact hall j (Nat.pos_of_ne_zero (fun h => hj (Fin.ext h)))

end Roots
end MaxwellNetwork
