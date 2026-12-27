import RootContacts
import LegGeometry

/-! Nondegeneracy of every rotating covariance block along the minimizing rays and both contact legs. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift BridgeSpectrum.Vision.Lift.Sew

def increment (z : Label n) : Coord n := fun k => (z k:ℝ) - 1/(n:ℝ)
def ray (i : Fin n) : Coord n := fun k => axis i k - 1/(n:ℝ)
def gate (i j : Fin n) : Coord n := (1/4:ℝ) • (ray i + ray j)

theorem reciprocal (hn : 3 ≤ n) : 0 < 1/(n:ℝ) ∧ 1/(n:ℝ) ≤ 1/3 := by
  have h : (3:ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨by positivity,one_div_le_one_div_of_le (by norm_num) h⟩

theorem ray_sum (i : Fin n) : ∑ k, ray i k = 0 := by
  have hp : (0:ℝ) < n := by exact_mod_cast (Nat.zero_le _ |>.trans_lt i.isLt)
  simp only [ray,sum_sub_distrib,axis_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

def regular (x : Coord n) : Prop := ∀ k, |x k| < 1 ∧ x k ≠ 0

theorem ray_regular (hn : 3 ≤ n) (i : Fin n) : regular (ray i) := by
  obtain ⟨h₁,h₂⟩ := reciprocal hn
  intro k
  by_cases h : k = i <;> simp only [ray,axis,h,if_true,if_false,abs_lt] <;>
    refine ⟨⟨by linarith,by linarith⟩,by intro he; linarith⟩

theorem gate_regular (hn : 3 ≤ n) {i j : Fin n} (hij : i ≠ j) :
    regular (gate i j) ∧ regular (gate i j - ray i) ∧ regular (gate i j - ray j) := by
  obtain ⟨h₁,h₂⟩ := reciprocal hn
  have h (k : Fin n) : ∀ a ∈ ({gate i j k, gate i j k - ray i k,
      gate i j k - ray j k} : Set ℝ), |a| < 1 ∧ a ≠ 0 := by
    intro a ha
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
    have cases : (k = i ∧ k ≠ j) ∨ (k ≠ i ∧ k = j) ∨ (k ≠ i ∧ k ≠ j) := by
      by_cases hi : k = i
      · exact .inl ⟨hi,hi.symm ▸ hij⟩
      by_cases hj : k = j
      · exact .inr (.inl ⟨hi,hj⟩)
      exact .inr (.inr ⟨hi,hj⟩)
    rcases ha with rfl|rfl|rfl <;> rcases cases with ⟨hi,hj⟩|⟨hi,hj⟩|⟨hi,hj⟩ <;>
      simp only [gate,Pi.smul_apply,Pi.add_apply,smul_eq_mul,ray,axis,hi,hj,hij,Ne.symm hij,if_true,if_false,abs_lt] <;>
      refine ⟨⟨by linarith,by linarith⟩,by intro he; linarith⟩
  exact ⟨fun k => h k _ (by simp),fun k => h k _ (by simp),fun k => h k _ (by simp)⟩

def block (a d : ℝ) := covariance (fun r => 2*π*(a+r*d))

theorem regular_block {x : Coord n} (hx : regular x) (a : ℝ) (k : Fin n) :
    good (block a (x k)) := by
  apply covariance_good (by fun_prop)
  rw [show 2*π*(a+1/2*x k)-2*π*(a+0*x k) = π*x k by ring]
  obtain ⟨h,h'⟩ := hx k
  obtain ⟨hl,hr⟩ := abs_lt.mp h
  rcases lt_or_gt_of_ne h' with hn|hp
  · exact (sin_neg_of_neg_of_neg_pi_lt (mul_neg_of_pos_of_neg pi_pos hn)
      (by nlinarith [pi_pos])).ne
  exact (sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hp) (by nlinarith [pi_pos])).ne'

theorem all_blocks (hn : 3 ≤ n) {i j : Fin n} (hij : i ≠ j) (a : ℝ) (k : Fin n) :
    good (block a (ray i k)) ∧ good (block a (gate i j k)) ∧
    good (block a (gate i j k - ray i k)) ∧ good (block a (gate i j k - ray j k)) := by
  obtain ⟨h,h',h''⟩ := gate_regular hn hij
  exact ⟨regular_block (ray_regular hn i) _ _,regular_block h _ _,
    regular_block h' _ _,regular_block h'' _ _⟩

end Roots
end MaxwellNetwork
