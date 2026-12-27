import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Field
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Finite estimates, lifted heights and root-lattice algebra for Sections 2, 4 and 5. -/
open Finset
open scoped Filter
noncomputable section

namespace MaxwellNetwork

variable {n : ℕ}

/-- The determinant argument on the positive eigenvalues in the comparison. -/
theorem product_bound (d : Fin n → ℝ) (i : Fin n) {a : ℝ}
    (hp : ∀ j, 0 ≤ d j) (hb : ∀ j, d j ≤ a) :
    (∏ j, d j) ≤ d i * a ^ (n - 1) := by
  have hi : i ∈ (univ : Finset (Fin n)) := mem_univ i
  calc
    _ = d i * ∏ j ∈ univ.erase i, d j := (mul_prod_erase _ d hi).symm
    _ ≤ d i * ∏ _j ∈ univ.erase i, a := by
        apply mul_le_mul_of_nonneg_left _ (hp i)
        exact prod_le_prod (fun j _ => hp j) (fun j _ => hb j)
    _ = _ := by rw [prod_const, card_erase_of_mem hi, card_univ, Fintype.card_fin]

/-- The same lower bound with positive denominator. -/
theorem determinant_lower (d : Fin n → ℝ) (i : Fin n) {a : ℝ} (ha : 0 < a)
    (hp : ∀ j, 0 ≤ d j) (hb : ∀ j, d j ≤ a) :
    (∏ j, d j) / a ^ (n - 1) ≤ d i :=
  (div_le_iff₀ (pow_pos ha _)).mpr (product_bound d i hp hb)


/-- Relative rigidity of all positive eigenvalues as a consequence of the
product and upper bounds, with no assumptions on their mutual separation. -/
theorem determinant_rigidity {ι : Type*} {l : Filter ι} {d : ι → Fin n → ℝ}
    {a : ι → ℝ} (ha : Filter.Tendsto a l (nhds 1))
    (hp : Filter.Tendsto (fun t => ∏ i, d t i) l (nhds 1))
    (hn : ∀ t i, 0 ≤ d t i) (hub : ∀ t i, d t i ≤ a t) (i : Fin n) :
    Filter.Tendsto (fun t => d t i) l (nhds 1) := by
  have ha' : ∀ᶠ t in l, 0 < a t := ha.eventually (lt_mem_nhds (by norm_num))
  have hpow : Filter.Tendsto (fun t => a t ^ (n-1)) l (nhds 1) := by
    simpa using ha.pow (n-1)
  have hlow : Filter.Tendsto (fun t => (∏ j, d t j) / a t ^ (n-1)) l (nhds 1) := by
    simpa using hp.div hpow (by norm_num)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow ha
  · exact ha'.mono fun t ht => determinant_lower (d t) i ht (hn t) (hub t)
  · exact Filter.Eventually.of_forall fun t => hub t i


/-- In signed normal distance s from the displaced crossing, the two branches
have the same value at s = 0. The linear and quadratic terms are exact. -/
theorem crossing (A B D s : ℝ) (hD : 0 < D) :
    let t := (B-A)/(4*D)
    let J := (A+B)/2 + D^2/2 + (B-A)^2/(8*D^2)
    A + 2*(D/2+t+s)^2 = J + (2*D+4*t)*s + 2*s^2 ∧
    B + 2*(-D/2+t+s)^2 = J - (2*D-4*t)*s + 2*s^2 := by
  dsimp
  constructor <;> field_simp <;> ring

theorem rate_correction (H x y T : ℝ) :
    let A := H+x
    let B := H+y
    let J := (A+B)/2 + 1/4 + (B-A)^2/4
    (A-J)/T = -1/(4*T) + (x-y)/(2*T) - (x-y)^2/(4*T) ∧
    ((A+B)/2-J)/T = -1/(4*T) - (x-y)^2/(4*T) := by
  dsimp
  by_cases h : T = 0
  · simp [h]
  · constructor <;> field_simp <;> ring

/-- A unit integer coordinate vector is a shortest branch label. -/
def UnitLabel (z : Fin n → ℤ) : Prop :=
  ∃ i, z i = 1 ∧ ∀ j, j ≠ i → z j = 0

theorem positive_coordinate (z : Fin n → ℤ) (hs : ∑ j, z j = 1) :
    ∃ i, 1 ≤ z i := by
  by_contra h
  have h' : ∀ j, z j ≤ 0 := by
    intro j
    have he : ¬ 1 ≤ z j := fun hj => h ⟨j,hj⟩
    omega
  have hh : ∑ j, z j ≤ 0 := sum_nonpos (fun j _ => h' j)
  omega

theorem unit_if_nonnegative (z : Fin n → ℤ) (hs : ∑ j, z j = 1)
    (hn : ∀ j, 0 ≤ z j) : UnitLabel z := by
  obtain ⟨i, hi⟩ := positive_coordinate z hs
  have h1 := single_le_sum (f := z) (fun j _ => hn j) (mem_univ i)
  have zi : z i = 1 := by omega
  refine ⟨i, zi, ?_⟩
  intro j hj
  have he : ∑ k ∈ univ.erase i, z k = 0 := by
    have h2 := add_sum_erase _ z (mem_univ i)
    omega
  have h3 := single_le_sum (f := z) (fun k _ => hn k)
    (mem_erase.mpr ⟨hj, mem_univ j⟩)
  exact le_antisymm (h3.trans (le_of_eq he)) (hn j)

theorem nonstandard_negative (z : Fin n → ℤ) (hs : ∑ j, z j = 1)
    (h : ¬ UnitLabel z) : ∃ j, z j ≤ -1 := by
  by_contra h'
  apply h
  apply unit_if_nonnegative z hs
  intro i
  have : ¬ z i ≤ -1 := fun hi => h' ⟨i,hi⟩
  omega

/-- For each nonminimal angular lift a root meets the shortening test. -/
theorem root_shortening (z : Fin n → ℤ) (hs : ∑ j, z j = 1)
    (h : ¬ UnitLabel z) : ∃ i j, i ≠ j ∧ 2 ≤ z i - z j := by
  obtain ⟨i, hi⟩ := positive_coordinate z hs
  obtain ⟨j, hj⟩ := nonstandard_negative z hs h
  exact ⟨i,j,by rintro rfl; omega, by omega⟩

/-- The second possible squared integer length is at least three. -/
theorem root_gap (z : Fin n → ℤ) (hs : ∑ j, z j = 1) (h : ¬ UnitLabel z) :
    3 ≤ ∑ j, (z j)^2 := by
  obtain ⟨j, hj⟩ := nonstandard_negative z hs h
  have hpos : ∀ i, 0 ≤ (z i)^2 - z i := by
    intro i
    rcases le_or_gt (z i) 0 with hi|hi
    · nlinarith [sq_nonneg (z i)]
    · have hi' : 1 ≤ z i := by omega
      nlinarith [mul_nonneg (show 0 ≤ z i by omega) (sub_nonneg.mpr hi')]
  have htwo : 2 ≤ (z j)^2 - z j := by nlinarith [sq_nonneg (z j + 1)]
  have hf := single_le_sum (f := fun i => (z i)^2 - z i)
    (fun i _ => hpos i) (mem_univ j)
  change (z j)^2 - z j ≤ ∑ i, ((z i)^2 - z i) at hf
  rw [sum_sub_distrib, hs] at hf
  omega

theorem unit_length (z : Fin n → ℤ) (hu : UnitLabel z) :
    ∑ j, (z j)^2 = 1 := by
  obtain ⟨i,hi,hj⟩ := hu
  rw [sum_eq_single_of_mem i (mem_univ i)]
  · rw [hi, one_pow]
  · intro j _ h
    simp [hj j h]

/-- The complete graph acts by the scalar n on every mean-zero vector. -/
theorem complete_scalar (u : Fin n → ℝ) (hu : ∑ j, u j = 0) (i : Fin n) :
    ∑ j, (u i - u j) = (n : ℝ) * u i := by
  simp [sum_sub_distrib, hu]

/-- The energy of the complete graph with each unoriented edge counted once. -/
theorem complete_energy (u : Fin n → ℝ) :
    (∑ i, ∑ j, (u i - u j)^2) / 2 =
      (n : ℝ) * (∑ i, (u i)^2) - (∑ i, u i)^2 := by
  have loop (i : Fin n) :
      (∑ j, (u i - u j)^2) = (n : ℝ) * (u i)^2 -
      (2 * u i) * (∑ j, u j) + (∑ j, (u j)^2) := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [loop, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem critical_matrix (v u : Fin n → ℝ) (hv : ∀ i, 0 < v i) (i : Fin n) :
    (∑ j, v i * v j * (u i / v i - u j / v j)) / v i =
      (∑ j, v j) / v i * u i - ∑ j, u j := by
  have he (j : Fin n) :
      v i * v j * (u i / v i - u j / v j) = v j * u i - v i * u j := by
    have hi := hv i
    have hj := hv j
    field_simp
    ring
  simp only [he, sum_sub_distrib, ← sum_mul, ← mul_sum]
  have hi := hv i
  field_simp

end MaxwellNetwork
