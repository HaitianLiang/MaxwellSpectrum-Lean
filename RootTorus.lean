import RootMinimum

/-! The endpoint in the lattice quotient and the exact cardinality of minimizing projected trajectories. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

def lattice (n : ℕ) : Setoid (Coord n) where
  r a b := ∃ z : Label n, (∑ k, z k) = 0 ∧ ∀ k, a k - b k = (z k:ℝ)
  iseqv := by
    constructor
    · intro a
      exact ⟨0,by simp,by simp⟩
    · rintro a b ⟨z,hz,h⟩
      exact ⟨-z,by simp [sum_neg_distrib,hz],fun k => by simp [← h k]⟩
    · rintro a b c ⟨z,hz,h⟩ ⟨w,hw,g⟩
      exact ⟨z+w,by simp [sum_add_distrib,hz,hw],
        fun k => by simp only [Pi.add_apply,Int.cast_add,← h k,← g k]; ring⟩

abbrev Torus (n : ℕ) := Quotient (lattice n)
def project (x : Coord n) : Torus n := Quotient.mk (lattice n) x

theorem end_condition (a : Coord n) (i : Fin n) :
    project a = project (ray i) ↔ ∃ z : Label n, (∑ k, z k) = 1 ∧ a = increment z := by
  constructor
  · intro he
    obtain ⟨q,hq,h⟩ : ∃ q : Label n, (∑ k, q k) = 0 ∧
        ∀ k, a k - ray i k = (q k:ℝ) := Quotient.exact he
    refine ⟨q+label i,by simp [sum_add_distrib,hq,label_sum],?_⟩
    funext k
    have hc := congrFun (increment_label i) k
    simp only [increment,Pi.add_apply,Int.cast_add] at hc ⊢
    linarith [h k]
  rintro ⟨z,hz,rfl⟩
  apply Quotient.sound
  refine ⟨z-label i,by simp [sum_sub_distrib,hz,label_sum],fun k => ?_⟩
  rw [← increment_label]
  simp only [increment,Pi.sub_apply,Int.cast_sub]
  ring

theorem same_endpoint (i j : Fin n) : project (ray i) = project (ray j) :=
  (end_condition _ _).mpr ⟨label i,label_sum i,(increment_label i).symm⟩

abbrev ImagePath (n : ℕ) := Time → Torus n × (Fin n → ℝ × ℝ)
def imagePath (p : Control n) : ImagePath n :=
  fun s => (project (path p s).1,(path p s).2)

theorem admissible_iff (p : Control n) (i : Fin n) :
    admissible p ↔ imagePath p finish = (project (ray i),0) := by
  change admissible p ↔ (project (angle p 1),space p 1) = (project (ray i),0)
  simp only [Prod.mk.injEq,end_condition,admissible,and_comm]

def branch (i : Fin n) := imagePath (candidate i)

theorem branch_injective : Function.Injective (@branch n) := by
  intro i j he
  by_contra hij
  let m : Time := ⟨1/2,by constructor <;> norm_num⟩
  have he' := congrArg Prod.fst (congrFun he m)
  simp only [branch,imagePath,candidate_path,straight] at he'
  obtain ⟨z,_,hz⟩ : ∃ z : Label n, (∑ k, z k) = 0 ∧
      ∀ k, (m.val • ray i) k - (m.val • ray j) k = (z k:ℝ) := Quotient.exact he'
  have h := hz i
  simp only [m,Pi.smul_apply,smul_eq_mul,ray,axis,if_pos rfl,if_true,if_neg hij] at h
  have h' : 2*(z i:ℝ) = 1 := by linarith
  have h'' : 2*z i = 1 := by exact_mod_cast h'
  omega

def minimizers (i : Fin n) : Set (ImagePath n) :=
  {γ | ∃ p : Control n, imagePath p finish = (project (ray i),0) ∧
    (∀ q : Control n, imagePath q finish = (project (ray i),0) → action p ≤ action q) ∧
    imagePath p = γ}

theorem all_minimizers (i : Fin n) : minimizers i = Set.range (@branch n) := by
  ext γ
  constructor
  · rintro ⟨p,hp,hmin,rfl⟩
    obtain ⟨hl,hh⟩ := minimum_control p ((admissible_iff p i).mpr hp)
    have hu := hmin (candidate i) ((admissible_iff _ _).mp (candidate_end i))
    rw [candidate_action] at hu
    obtain ⟨j,hj⟩ := hh (le_antisymm hu hl)
    exact ⟨j,by funext s; simp only [branch,imagePath,candidate_path,hj]⟩
  rintro ⟨j,rfl⟩
  refine ⟨candidate j,(admissible_iff _ _).mp (candidate_end j),fun q hq => ?_,rfl⟩
  rw [candidate_action]
  exact (minimum_control q ((admissible_iff _ _).mpr hq)).1

theorem exactly_n (i : Fin n) : (minimizers i).ncard = n := by
  rw [all_minimizers]
  have h := Set.ncard_congr (s := (Set.univ : Set (Fin n))) (t := Set.range (@branch n))
    (fun j _ => branch j) (fun j _ => Set.mem_range_self j)
    (fun _ _ _ _ he => branch_injective he) (by
      rintro _ ⟨j,rfl⟩
      exact ⟨j,Set.mem_univ j,rfl⟩)
  simpa [Set.ncard_univ,Nat.card_eq_fintype_card] using h.symm

end Roots
end MaxwellNetwork
