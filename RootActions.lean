import RootGram

/-! All nearest angular lifts, their energy separation and the perturbed well heights. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

theorem length_formula {z : Label n} (hz : ∑ k, z k = 1) :
    lengthSq (increment z) = ((∑ k, (z k)^2 : ℤ):ℝ) - 1/(n:ℝ) := by
  obtain ⟨i,_⟩ := positive_coordinate z hz
  have hp : (0:ℝ) < n := by exact_mod_cast (Nat.zero_le _ |>.trans_lt i.isLt)
  have h : (∑ k, (z k:ℝ)) = 1 := by exact_mod_cast hz
  simp only [lengthSq,increment,sub_sq,sum_add_distrib,sum_sub_distrib,
    ← sum_mul,← mul_sum,h,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Int.cast_sum,Int.cast_pow]
  field_simp
  ring

def label (i : Fin n) : Label n := fun k => if k = i then 1 else 0

theorem label_sum (i : Fin n) : ∑ k, label i k = 1 := by simp [label]

theorem unit_unique {z : Label n} : UnitLabel z ↔ ∃ i, z = label i := by
  constructor
  · rintro ⟨i,h,k⟩
    refine ⟨i,funext fun j => ?_⟩
    by_cases he : j = i
    · subst j; simp [label,h]
    simp [label,he,k j he]
  rintro ⟨i,rfl⟩
  exact ⟨i,by simp [label],fun j hj => by simp [label,hj]⟩

theorem increment_label (i : Fin n) : increment (label i) = ray i := by
  ext k; simp [increment,label,ray,axis]

theorem ray_length (i : Fin n) : lengthSq (ray i) = 1 - 1/(n:ℝ) := by
  rw [← increment_label,length_formula (label_sum _),
    unit_length _ (unit_unique.mpr ⟨i,rfl⟩),Int.cast_one]

theorem lift_bound {z : Label n} (hz : ∑ k, z k = 1) :
    (∃ i, z = label i) ∨ 3-1/(n:ℝ) ≤ lengthSq (increment z) := by
  by_cases h : UnitLabel z
  · exact Or.inl (unit_unique.mp h)
  right
  rw [length_formula hz]
  gcongr
  exact_mod_cast root_gap z hz h

theorem ray_injective : Function.Injective (@ray n) := by
  intro i j h
  by_contra hij
  have he := congrFun h i
  simp [ray,axis,hij] at he

def height (d : Coord n) (i : Fin n) := lengthSq (ray i + d)/2

theorem height_eq (d : Coord n) (hd : ∑ k, d k = 0) (i : Fin n) :
    height d i = (1-1/(n:ℝ))/2 + d i + lengthSq d / 2 := by
  have h1 : (∑ k, ray i k * d k) = d i := by
    simp only [ray,sub_mul,sum_sub_distrib,← mul_sum,hd,mul_zero,sub_zero]
    simp [axis,ite_mul]
  rw [height,← ray_length i]
  simp only [lengthSq,Pi.add_apply,add_sq,sum_add_distrib,mul_assoc,← mul_sum,h1]
  ring

theorem contact_delta (i j : Fin n) :
    (1/2:ℝ) • ray i - (1/2:ℝ) • ray j = halfRoot i j := by
  ext k; simp [ray,halfRoot,root]; ring

end Roots
end MaxwellNetwork
