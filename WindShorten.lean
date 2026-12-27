import MassExterior

/-! A single lattice translation reduces an arbitrary winding to a minimizing one. The gain controls the size of the original winding. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


def windShift (i j : Fin n) : Shift n :=
  ⟨label i - label j, by
    change ∑ l, (label i - label j) l = 0
    simp [sum_sub_distrib,label_sum]⟩

theorem windShift_eq (i j : Fin n) : ray i + shift (windShift j i) = ray j := by
  ext l
  simp only [ray,axis,Pi.add_apply,shift,windShift,embed,Pi.sub_apply,Int.cast_sub,label,
    apply_ite Int.cast,Int.cast_zero,Int.cast_one]
  ring

theorem winding_max (i : Fin n) (k : Shift n) :
    ∃ j : Fin n, ∃ r : Shift n, ray i + shift k = ray j + shift r ∧
      0 ≤ shift r j ∧ ∀ l, |shift k l| ≤ (n:ℝ) * (shift r j + 1) := by
  let z := label i+k.val
  have hz : ∑ j, z j = 1 := by
    simp only [z,Pi.add_apply,sum_add_distrib,label_sum,show ∑ j, k.val j = 0 from k.property,add_zero]
  obtain ⟨j,_,hj⟩ := exists_max_image univ z ⟨i,mem_univ i⟩
  obtain ⟨p,hp⟩ := positive_coordinate z hz
  have hm : 1 ≤ z j := hp.trans (hj p (mem_univ _))
  let r := windShift i j + k
  have he : shift r j = (z j:ℝ) - 1 := by
    simp only [shift,r,windShift,embed,AddSubgroup.coe_add,Pi.add_apply,Pi.sub_apply,z,
      Int.cast_add,Int.cast_sub,show label j j = 1 by simp [label],Int.cast_one]
    ring
  refine ⟨j,r,by rw [show r = windShift i j + k from rfl,shift_add,← add_assoc,windShift_eq],
    by rw [he]; exact sub_nonneg.mpr (by exact_mod_cast hm),fun l => ?_⟩
  rw [he,sub_add_cancel]
  change |(k.val l:ℝ)| ≤ _
  have hb : 1 - z l ≤ (n:ℤ) * z j := by
    have h : (∑ a, if a = l then 0 else z a) ≤ ∑ _ : Fin n, z j := by
      apply sum_le_sum
      intro a ha
      split
      · omega
      exact hj a ha
    have hu : (∑ a, if a = l then 0 else z a) + z l = 1 := by
      have hh : (∑ a, if a = l then z a else 0) = z l := by simp
      conv_lhs => rhs; rw [← hh]
      rw [← sum_add_distrib]
      refine Eq.trans ?_ hz
      apply sum_congr rfl
      intro a _
      by_cases h' : a = l <;> simp [h']
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
    omega
  have hn : 1 ≤ (n:ℤ) := by exact_mod_cast (show 1 ≤ n by have := i.isLt; omega)
  have hu := hj l (mem_univ _)
  have hv : z j ≤ (n:ℤ) * z j := le_mul_of_one_le_left (by omega) hn
  have hl : 0 ≤ label i l ∧ label i l ≤ 1 := by simp [label]; split <;> simp
  have hl' : z l = label i l + k.val l := rfl
  exact_mod_cast (show |k.val l| ≤ (n:ℤ) * z j by rw [abs_le]; constructor <;> omega)

theorem winding_drop (j : Fin n) (r : Shift n) (y : Coord n) :
    shift r j ≤ lengthSq y - lengthSq (y - shift r) ∨
    shift r j ≤ lengthSq (ray j + shift r - y) - lengthSq (ray j - y) := by
  have h : ∑ i, ray j i * shift r i = shift r j := by
    simp only [ray,sub_mul,sum_sub_distrib,← mul_sum,shift_sum,mul_zero,sub_zero]
    simp [axis,ite_mul]
  have he : lengthSq y - lengthSq (y-shift r) +
      (lengthSq (ray j+shift r-y) - lengthSq (ray j-y)) = 2 * shift r j := by
    conv_rhs => rw [← h]
    simp only [lengthSq,← sum_sub_distrib,← sum_add_distrib,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [Pi.sub_apply,Pi.add_apply]
    ring
  by_cases hd : shift r j ≤ lengthSq y - lengthSq (y - shift r)
  · exact Or.inl hd
  exact Or.inr (by linarith)

end Roots
end MaxwellNetwork
