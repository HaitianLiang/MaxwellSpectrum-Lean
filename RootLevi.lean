import Network
import Bracket

/-! The root model's Levi tensor spans the missing directions and has no nontrivial orthogonal splitting. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

abbrev Coord (n : ℕ) := Fin n → ℝ
abbrev Data (n : ℕ) := Coord n × Coord n

def allowed (v : Data n) : Prop := ∑ i, v.1 i = 0
def detAt (i : Fin n) (v w : Data n) := v.1 i*w.2 i - w.1 i*v.2 i
def levi (v w : Data n) : Coord n := fun i => 2*π*detAt i v w
def axis (i : Fin n) : Coord n := fun k => if k = i then 1 else 0
def root (i j : Fin n) : Coord n := axis i - axis j

theorem axis_sum (i : Fin n) : ∑ k, axis i k = 1 := by simp [axis]
theorem root_sum (i j : Fin n) : ∑ k, root i j k = 0 := by
  simp only [root,Pi.sub_apply,Finset.sum_sub_distrib,axis_sum,sub_self]

theorem angular (i j : Fin n) : allowed (root i j,0) := root_sum _ _
theorem spatial (i : Fin n) : allowed (0,axis i) := by simp [allowed]

theorem spans_axis (i j : Fin n) (hij : i ≠ j) :
    levi (root i j,0) (0,axis i) = (2*π) • axis i := by
  funext k
  by_cases hk : k = i
  · subst k; simp [levi,detAt,root,axis,hij]
  simp [levi,detAt,axis,hk]

theorem missing_directions (hn : 2 ≤ n) (y : Coord n) :
    ∃ v w : Fin n → Data n, (∀ i, allowed (v i) ∧ allowed (w i)) ∧
      y = ∑ i, (y i/(2*π)) • levi (v i) (w i) := by
  have h (i : Fin n) : ∃ j : Fin n, i ≠ j := by
    by_cases hi : i.val = 0
    · exact ⟨⟨1,by omega⟩,by intro he; have := congrArg Fin.val he; simp_all⟩
    · exact ⟨⟨0,by omega⟩,fun he => hi (congrArg Fin.val he)⟩
  choose j hj using h
  refine ⟨fun i => (root i (j i),0),fun i => (0,axis i),
    fun i => ⟨angular _ _,spatial _⟩,?_⟩
  funext k
  simp only [sum_apply,spans_axis _ _ (hj _),Pi.smul_apply,smul_eq_mul]
  rw [sum_eq_single_of_mem k (mem_univ _)]
  · simp [axis,pi_ne_zero]
  intro b _ hbk
  simp [axis,Ne.symm hbk]

def silent (U : Set (Data n)) (i : Fin n) : Prop :=
  ∀ v ∈ U, v.1 i = 0 ∧ v.2 i = 0

theorem full_plane {U V : Set (Data n)} {i : Fin n}
    (hc : ∀ v ∈ U, ∀ w ∈ V, detAt i v w = 0)
    {a b : Data n} (ha : a ∈ U) (hb : b ∈ U) (h : detAt i a b ≠ 0) : silent V i := by
  intro w hw
  have h₁ := hc a ha w hw
  have h₂ := hc b hb w hw
  constructor
  · apply (mul_eq_zero.mp (show detAt i a b * w.1 i = 0 by
      unfold detAt at *
      linear_combination b.1 i * h₁ - a.1 i * h₂)).resolve_left h
  · apply (mul_eq_zero.mp (show detAt i a b * w.2 i = 0 by
      unfold detAt at *
      linear_combination b.2 i * h₁ - a.2 i * h₂)).resolve_left h

theorem partition {U V : Set (Data n)} (i j : Fin n) (hij : i ≠ j)
    (hs : ∀ p, allowed p → ∃ a ∈ U, ∃ b ∈ V, a+b = p)
    (hc : ∀ a ∈ U, ∀ b ∈ V, detAt i a b = 0) : silent U i ∨ silent V i := by
  obtain ⟨a,ha,b,hb,he⟩ := hs _ (angular i j)
  obtain ⟨c,hc',d,hd,hf⟩ := hs _ (spatial i)
  have h : detAt i (a+b) (c+d) = 1 := by rw [he,hf]; simp [detAt,root,axis,hij]
  have h1 := hc a ha d hd
  have h2 := hc c hc' b hb
  by_cases k : detAt i a c = 0
  · left
    apply full_plane (a := b) (b := d) _ hb hd
    · intro e
      simp only [detAt,Prod.fst_add,Prod.snd_add,Pi.add_apply] at *
      nlinarith only [h,h1,h2,k,e]
    intro v hv u hu
    unfold detAt
    have h3 := hc u hu v hv
    unfold detAt at h3
    linarith
  exact Or.inr (full_plane hc ha hc' k)

theorem all_silent {U : Set (Data n)} (h : ∀ i, silent U i) : ∀ u ∈ U, u = 0 := by
  intro u hu
  exact Prod.ext (funext fun i => (h i u hu).1) (funext fun i => (h i u hu).2)

theorem no_product (hn : 2 ≤ n) (U V : Set (Data n))
    (hu : ∀ a ∈ U, allowed a)
    (hs : ∀ p, allowed p → ∃ a ∈ U, ∃ b ∈ V, a+b = p)
    (hc : ∀ a ∈ U, ∀ b ∈ V, levi a b = 0) :
    (∀ a ∈ U, a = 0) ∨ (∀ b ∈ V, b = 0) := by
  have h0 (i : Fin n) : silent U i ∨ silent V i := by
    obtain ⟨j,hj⟩ : ∃ j : Fin n, i ≠ j := by
      by_cases hi : i.val = 0
      · exact ⟨⟨1,by omega⟩,by intro he; have := congrArg Fin.val he; simp_all⟩
      exact ⟨⟨0,by omega⟩,fun he => hi (congrArg Fin.val he)⟩
    apply partition i j hj hs
    intro a ha b hb
    have he : 2*π * detAt i a b = 0 := congrFun (hc a ha b hb) i
    exact (mul_eq_zero.mp he).resolve_left (by positivity)
  by_cases h : ∀ i, silent U i
  · exact Or.inl (all_silent h)
  push_neg at h
  obtain ⟨i,hi⟩ := h
  have hv := (h0 i).resolve_left hi
  right
  apply all_silent
  intro j
  by_contra hj
  have hij : i ≠ j := fun he => hj (he ▸ hv)
  have hu' := (h0 j).resolve_right hj
  obtain ⟨a,ha,b,hb,he⟩ := hs _ (angular i j)
  have he' (k) : a.1 k + b.1 k = root i j k := congrFun (congrArg Prod.fst he) k
  have ea : a.1 = axis i := by
    funext k
    by_cases hk : k = i
    · subst k
      have h1 := he' i
      simpa [root,axis,hij,(hv b hb).1] using h1
    by_cases hl : k = j
    · subst k; simp [axis,hk,(hu' a ha).1]
    rcases h0 k with h|h
    · simp [axis,hk,(h a ha).1]
    simpa [axis,root,hk,hl,(h b hb).1] using he' k
  have hn' := hu a ha
  rw [allowed,ea,axis_sum] at hn'
  norm_num at hn'

end Roots
end MaxwellNetwork
