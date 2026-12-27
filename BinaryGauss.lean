import JointSew
import Mathlib.Probability.ProductMeasure

/-! The independent midpoint variables of a binary subdivision, on a fixed countable product. -/
noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal
namespace BridgeSpectrum
namespace Vision
namespace Lift
namespace Sew
namespace WienerTree

abbrev Node := List Bool
abbrev Tree := Node → ℝ
def source : Measure Tree := Measure.infinitePi fun _ => midLaw
instance treeProbability : IsProbabilityMeasure source := by unfold source; infer_instance

def child (b : Bool) (w : Tree) : Tree := fun k => w (b :: k)
def joinTree (z : ℝ × Tree × Tree) : Tree
  | [] => z.1
  | false :: k => z.2.1 k
  | true :: k => z.2.2 k

theorem join_meas : Measurable joinTree := by
  apply measurable_pi_lambda
  rintro (_|⟨(_|_),k⟩)
  · exact measurable_fst
  · exact (measurable_pi_apply _).comp measurable_snd.fst
  · exact (measurable_pi_apply _).comp measurable_snd.snd

theorem child_meas (b : Bool) : Measurable (child b) :=
  measurable_pi_lambda _ fun k => measurable_pi_apply (b::k)

def subnodes (s : Finset Node) (b : Bool) :=
  s.preimage (List.cons b) (fun _ _ _ _ h => (List.cons.inj h).2)

theorem factor_nodes (s : Finset Node) (f : Node → ℝ≥0∞) :
    (∏ j ∈ s, f j) = (if [] ∈ s then f [] else 1) *
      ((∏ j ∈ subnodes s false, f (false :: j)) * ∏ j ∈ subnodes s true, f (true :: j)) := by
  let t (b : Bool) := (subnodes s b).image (List.cons b)
  have h : s.erase [] = t false ∪ t true := by
    ext k
    rcases k with _|⟨(_|_),k⟩ <;> simp [t,subnodes,Finset.mem_preimage]
  have hd : Disjoint (t false) (t true) := by
    rw [Finset.disjoint_left]
    intro k hk hl
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨b,_,he⟩ := Finset.mem_image.mp hl
    cases he
  have hprod (b : Bool) : ∏ k ∈ t b, f k = ∏ k ∈ subnodes s b, f (b::k) :=
    Finset.prod_image (fun _ _ _ _ e => (List.cons.inj e).2)
  rw [← hprod,← hprod,← Finset.prod_union hd,← h]
  by_cases h0 : [] ∈ s
  · rw [if_pos h0,Finset.mul_prod_erase _ _ h0]
  · rw [if_neg h0,one_mul,Finset.erase_eq_of_not_mem h0]

theorem join_law : (space source).map joinTree = source := by
  apply Measure.eq_infinitePi (fun _ => midLaw)
  intro s t ht
  let side (b : Bool) := Set.pi (↑(subnodes s b)) (fun k => t (b::k))
  have hpre : joinTree ⁻¹' (Set.pi (↑s) t) =
      (if [] ∈ s then t [] else univ) ×ˢ (side false ×ˢ side true) := by
    ext z
    simp only [mem_preimage,Set.mem_pi,Finset.mem_coe,mem_prod,side,subnodes,Finset.mem_preimage]
    constructor
    · intro h
      refine ⟨?_,fun j hj => h _ hj,fun j hj => h _ hj⟩
      split
      · exact h _ ‹[] ∈ s›
      · exact mem_univ _
    · rintro ⟨ha,hb,hc⟩ (_|⟨(_|_),k⟩) hi
      · rw [if_pos hi] at ha
        exact ha
      · exact hb _ hi
      · exact hc _ hi
  have he (b : Bool) : source (side b) = ∏ k ∈ subnodes s b, midLaw (t (b::k)) :=
    Measure.infinitePi_pi (fun _ => midLaw) (s := subnodes s b) (t := fun k => t (b::k))
      (fun i hi => ht _ (Finset.mem_preimage.mp hi))
  rw [Measure.map_apply join_meas (MeasurableSet.pi s.countable_toSet ht),hpre,
    space,Measure.prod_prod,Measure.prod_prod,he,he,factor_nodes s]
  split <;> simp_all only [if_true,if_false,measure_univ]

theorem child_law (b : Bool) : source.map (child b) = source := by
  conv_lhs => rw [← join_law,Measure.map_map (child_meas _) join_meas]
  cases b
  · change (midLaw.prod (source.prod source)).map (Prod.fst ∘ Prod.snd) = _
    rw [← Measure.map_map measurable_fst measurable_snd,Measure.map_snd_prod,
      measure_univ,one_smul,Measure.map_fst_prod,measure_univ,one_smul]
  · change (midLaw.prod (source.prod source)).map (Prod.snd ∘ Prod.snd) = _
    rw [← Measure.map_map measurable_snd measurable_snd,Measure.map_snd_prod,
      measure_univ,one_smul,Measure.map_snd_prod,measure_univ,one_smul]

theorem node_law : source.map (fun w => w []) = midLaw := by
  rw [← join_law,Measure.map_map (measurable_pi_apply _) join_meas]
  change (midLaw.prod (source.prod source)).map Prod.fst = _
  rw [Measure.map_fst_prod,measure_univ,one_smul]

end WienerTree
end Sew
end Lift
end Vision
end BridgeSpectrum
