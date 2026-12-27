import RootFields

/-! The two and only two shortest contact displacements between every pair of distinct branches. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

abbrev Label (n : ℕ) := Fin n → ℤ
def embed (z : Label n) : Coord n := fun k => (z k : ℝ)
def lengthSq (x : Coord n) := ∑ k, (x k)^2
def halfRoot (i j : Fin n) : Coord n := (1/2:ℝ) • root i j
def delta (i j : Fin n) (z : Label n) := halfRoot i j + embed z

theorem root_length {i j : Fin n} (hij : i ≠ j) :
    lengthSq (halfRoot i j) = 1/2 := by
  have h (k) : (halfRoot i j k)^2 = (axis i k + axis j k)/4 := by
    by_cases hi : k = i
    · subst k; norm_num [halfRoot,root,axis,hij]
    by_cases hj : k = j
    · subst k; norm_num [halfRoot,root,axis,hi]
    simp [axis,halfRoot,root,hi,hj]
  simp only [lengthSq,h,← Finset.sum_div,sum_add_distrib,axis_sum]
  norm_num

theorem half_integer (q : ℤ) :
    (1/2:ℝ)^2 ≤ (1/2 + (q:ℝ))^2 ∧
    ((1/2:ℝ)^2 = (1/2 + (q:ℝ))^2 → q = 0 ∨ q = -1) := by
  have h : 0 ≤ q ∨ q ≤ -1 := by omega
  have ha : (0:ℝ) ≤ (q:ℝ)*((q:ℝ)+1) := by
    rcases h with h|h
    · have hh : (0:ℝ) ≤ (q:ℝ) := by exact_mod_cast h
      positivity
    · have hh : (q:ℝ) ≤ -1 := by exact_mod_cast h
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  refine ⟨by nlinarith,fun he => ?_⟩
  have hh : (q:ℝ)*((q:ℝ)+1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hh with h|h
  · exact Or.inl (by exact_mod_cast h)
  exact Or.inr (by exact_mod_cast (show (q:ℝ) = -1 by linarith))

theorem pointwise {i j : Fin n} (hij : i ≠ j) (z : Label n) (k : Fin n) :
    (halfRoot i j k)^2 ≤ (delta i j z k)^2 := by
  by_cases hi : k = i
  · subst k
    simpa [delta,embed,halfRoot,root,axis,hij] using (half_integer (z i)).1
  by_cases hj : k = j
  · subst k
    have he := (half_integer (-z j)).1
    rw [Int.cast_neg] at he
    simp [delta,embed,halfRoot,root,axis,hi]
    nlinarith
  simpa [delta,embed,halfRoot,root,axis,hi,hj] using sq_nonneg (z k : ℝ)

theorem nearest {i j : Fin n} (hij : i ≠ j) (z : Label n) :
    1/2 ≤ lengthSq (delta i j z) := by
  rw [← root_length hij]
  exact sum_le_sum (fun k _ => pointwise hij z k)

theorem two_contacts {i j : Fin n} (hij : i ≠ j) {z : Label n} (hz : ∑ k, z k = 0) :
    lengthSq (delta i j z) = 1/2 ↔
      delta i j z = halfRoot i j ∨ delta i j z = -halfRoot i j := by
  constructor
  · intro he
    have hk : ∀ k, (halfRoot i j k)^2 = (delta i j z k)^2 := by
      intro k
      by_contra hn
      have h := sum_lt_sum (s := univ) (fun r _ => pointwise hij z r)
        ⟨k,mem_univ k,lt_of_le_of_ne (pointwise hij z k) hn⟩
      change lengthSq _ < lengthSq _ at h
      rw [root_length hij,he] at h
      exact (lt_irrefl _ h)
    have hoff (k : Fin n) (hi : k ≠ i) (hj : k ≠ j) : z k = 0 := by
      simpa [halfRoot,root,axis,hi,hj,delta,embed] using (hk k).symm
    have hsum : z i + z j = 0 := by
      have hh : ∑ k, z k = ∑ k, ((if k = i then z i else 0) + (if k = j then z j else 0)) := by
        apply sum_congr rfl
        intro k _
        by_cases hi : k = i
        · subst k; simp [hij]
        by_cases hj : k = j
        · subst k; simp [hi]
        simp [hi,hj,hoff k hi hj]
      simpa [sum_add_distrib] using (hh.symm.trans hz)
    have hi : z i = 0 ∨ z i = -1 := (half_integer (z i)).2
      (by simpa [halfRoot,root,axis,hij,delta,embed] using hk i)
    rcases hi with hi|hi
    · left
      have hj : z j = 0 := by omega
      funext k
      have hk' : z k = 0 := by
        by_cases h : k = i
        · exact h ▸ hi
        by_cases l : k = j
        · exact l ▸ hj
        exact hoff k h l
      simp [delta,embed,hk']
    · right
      have hj : z j = 1 := by omega
      funext k
      by_cases h : k = i
      · subst k; norm_num [delta,halfRoot,root,axis,embed,hi,hij]
      by_cases l : k = j
      · subst k; norm_num [delta,halfRoot,root,axis,embed,hj,h]
      simp [delta,halfRoot,root,axis,embed,h,l,hoff k h l]
  · rintro (h|h)
    · rw [h,root_length hij]
    rw [h]
    simpa [lengthSq] using root_length hij

theorem both_contacts {i j : Fin n} (hij : i ≠ j) :
    ∃ z₁ z₂ : Label n, (∑ k, z₁ k) = 0 ∧ (∑ k, z₂ k) = 0 ∧
      delta i j z₁ = halfRoot i j ∧ delta i j z₂ = -halfRoot i j ∧
      delta i j z₁ ≠ delta i j z₂ := by
  let z : Label n := fun k => (if k = j then 1 else 0) - (if k = i then 1 else 0)
  have h1 : delta i j 0 = halfRoot i j := by ext; simp [delta,embed]
  have h2 : delta i j z = -halfRoot i j := by
    funext k
    simp only [delta,halfRoot,embed,z,root,axis,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
      Pi.neg_apply,smul_eq_mul,Int.cast_sub,apply_ite Int.cast,Int.cast_one,Int.cast_zero]
    ring
  refine ⟨0,z,by simp,by simp [z,sum_sub_distrib],h1,h2,?_⟩
  rw [h1,h2]
  intro e
  have h := congrFun e i
  norm_num [halfRoot,root,axis,hij] at h

theorem distinct_lifts {z : Label n} (hz : ∑ k, z k = 0) (hne : z ≠ 0) :
    2 ≤ lengthSq (embed z) := by
  have hp : ∃ i, 1 ≤ z i := by
    by_contra! h
    have hle (k) (_ : k ∈ (univ : Finset (Fin n))) : z k ≤ 0 := by have := h k; omega
    have he := (sum_eq_sum_iff_of_le hle).mp (by simpa using hz)
    exact hne (funext fun k => he k (mem_univ k))
  obtain ⟨i,hi⟩ := hp
  have hn : ∃ j, z j ≤ -1 := by
    by_contra! h
    have hle (k) (_ : k ∈ (univ : Finset (Fin n))) : 0 ≤ z k := by have := h k; omega
    have he := single_le_sum hle (mem_univ i)
    omega
  obtain ⟨j,hj⟩ := hn
  have hij : i ≠ j := by rintro rfl; omega
  have h := sum_le_sum_of_subset_of_nonneg (show ({i,j} : Finset (Fin n)) ⊆ univ by simp)
    (f := fun k => (embed z k)^2) (fun _ _ _ => sq_nonneg _)
  refine le_trans ?_ h
  rw [sum_pair hij]
  have ha : (1:ℝ) ≤ (z i:ℝ) := by exact_mod_cast hi
  have hb : (z j:ℝ) ≤ -1 := by exact_mod_cast hj
  unfold embed
  nlinarith [sq_nonneg ((z i:ℝ)-1),sq_nonneg ((z j:ℝ)+1)]

end Roots
end MaxwellNetwork
