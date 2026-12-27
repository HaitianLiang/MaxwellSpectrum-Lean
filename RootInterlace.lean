import RootSecular

/-! The secular equation, simple eigenspaces and the eigenvalue in each open gap of the limiting matrix. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

def rankMode (a : Coord n) (r : ℝ) (x : Coord n) : Prop :=
  ∀ k, a k * x k - ∑ j, x j = r * x k
def eigen (a : Coord n) (r : ℝ) : Prop := ∃ x : Coord n, x ≠ 0 ∧ rankMode a r x
def vector (a : Coord n) (r : ℝ) : Coord n := fun k => (a k - r)⁻¹

variable {a τ : Coord n} {r : ℝ} {i j : Fin n}

theorem simple_poles (ha : Function.Injective a) (i : Fin n) : ¬ eigen a (a i) := by
  rintro ⟨x,hx,h⟩
  have hs : ∑ k, x k = 0 := by linarith [h i]
  have he (k) (hk : k ≠ i) : x k = 0 := by
    have hz : (a k - a i)*x k = 0 := by linarith [h k]
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (ha.ne hk))
  rw [sum_eq_single_of_mem i (mem_univ _) (fun k _ hk => he k hk)] at hs
  apply hx
  funext k
  by_cases hk : k = i
  · subst k; exact hs
  exact he k hk

theorem simple_vector (h : ∀ k, a k ≠ r) {x : Coord n} (hx : rankMode a r x) :
    x = (∑ j, x j) • vector a r := by
  funext i
  rw [Pi.smul_apply,smul_eq_mul,vector,← div_eq_mul_inv,eq_div_iff (sub_ne_zero.mpr (h i))]
  linarith [hx i]

theorem secular_eigen (i : Fin n) (h : ∀ k, a k ≠ r) :
    eigen a r ↔ secular a r = 1 := by
  constructor
  · rintro ⟨x,hx,hv⟩
    have he := simple_vector h hv
    have hs : ∑ j, x j ≠ 0 := by
      intro hk
      rw [hk,zero_smul] at he
      exact hx he
    have ht : (∑ j, x j) = (∑ j, x j)*secular a r := by
      conv => lhs; arg 2; ext j; rw [congrFun he j]
      simp only [Pi.smul_apply,smul_eq_mul,vector,secular,← mul_sum]
    exact mul_left_cancel₀ hs (ht.symm.trans (mul_one _).symm)
  intro he
  refine ⟨vector a r,?_,?_⟩
  · intro hz
    exact inv_ne_zero (sub_ne_zero.mpr (h i)) (congrFun hz i)
  intro k
  change a k * (a k-r)⁻¹ - secular a r = r * (a k-r)⁻¹
  rw [he]
  linarith [mul_inv_cancel₀ (sub_ne_zero.mpr (h k))]

theorem pole_distinct (hτ : Function.Injective τ) : Function.Injective (pole τ) := by
  intro i j he
  have hs : 0 < ∑ k, potential τ k := sum_pos (fun _ _ => exp_pos _) ⟨i,mem_univ _⟩
  have hi : 0 < potential τ i := exp_pos _
  have hj : 0 < potential τ j := exp_pos _
  unfold pole at he
  rw [div_eq_div_iff hi.ne' hj.ne'] at he
  have hh := Real.exp_injective (show exp (-τ j/2) = exp (-τ i/2) from mul_left_cancel₀ hs.ne' he)
  exact hτ (by linarith)

theorem critical_interlacing (hτ : Function.Injective τ)
    (hij : pole τ i < pole τ j) (hadj : ∀ k, pole τ k ≤ pole τ i ∨ pole τ j ≤ pole τ k) :
    (∃! r, r ∈ Ioo (pole τ i) (pole τ j) ∧ eigen (pole τ) r) ∧
    ∀ r, eigen (pole τ) r → ∀ x, rankMode (pole τ) r x →
      x = (∑ k, x k) • vector (pole τ) r := by
  have hp := pole_distinct hτ
  have h (r) (hr : r ∈ Ioo (pole τ i) (pole τ j)) : ∀ k, pole τ k ≠ r := by
    intro k
    rcases hadj k with hk|hk
    · exact (hk.trans_lt hr.1).ne
    exact (hr.2.trans_le hk).ne'
  obtain ⟨r,⟨hr,he⟩,hu⟩ := interlace hp hij hadj
  refine ⟨⟨r,⟨hr,(secular_eigen i (h r hr)).mpr he⟩,fun v hv =>
    hu v ⟨hv.1,(secular_eigen i (h v hv.1)).mp hv.2⟩⟩,?_⟩
  intro v hv x hx
  exact simple_vector (a := pole τ) (r := v) (fun k hk => simple_poles hp k (hk.symm ▸ hv)) hx

theorem ground_vector (τ : Coord n) : rankMode (pole τ) 0 (potential τ) := by
  intro k
  rw [pole,div_mul_cancel₀ _ (show potential τ k ≠ 0 from (exp_pos _).ne'),sub_self,zero_mul]

end Roots
end MaxwellNetwork
