import ExponentialGap

/-! Small compact anchors at the two limiting midpoints. Their locations are uniform over the critical window. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology ContDiff
namespace BridgeSpectrum
namespace Vision
namespace Lift
namespace Trial
open Pair

open Metric

theorem choose_anchor {x : Pose} {U : Set Pose} (hU : U ∈ 𝓝 x) (hf : U ⊆ fundamental) :
    ∃ A : Anchor, x ∈ interior A.region ∧ A.region ⊆ U := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp hU
  let D := closedBall x (r/2)
  have hc : IsCompact D := isCompact_closedBall _ _
  have hi : x ∈ interior D := mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ (half_pos hr))
  have hs : D ⊆ U := (closedBall_subset_ball (half_lt_self hr)).trans h
  have hp : 0 < (volume : Measure Pose) D :=
    (isOpen_interior.measure_pos volume ⟨x,hi⟩).trans_le (measure_mono interior_subset)
  have he : 0 < base.real D := by
    rw [measureReal_def,base,Measure.restrict_apply hc.measurableSet,inter_eq_left.mpr (hs.trans hf)]
    exact ENNReal.toReal_pos hp.ne' hc.measure_lt_top.ne
  exact ⟨⟨D,hc,he⟩,hi,hs⟩

def interiorChart := {z : Pose | 0 < z.2.2 ∧ z.2.2 < π}

theorem interior_open : IsOpen interiorChart :=
  isOpen_Ioo.preimage (continuous_snd.comp continuous_snd)

theorem anchors {U V : Set Pose} (hp : U ∈ 𝓝 (target (π/4))) (hm : V ∈ 𝓝 (target (3*π/4))) :
    ∃ P N : Anchor, target (π/4) ∈ interior P.region ∧ target (3*π/4) ∈ interior N.region ∧
      P.region ⊆ U ∧ N.region ⊆ V ∧ Disjoint P.region N.region ∧
      (∀ d : ℝ, |d-π/2| ≤ 1/4 → P.region ⊆ sectorPlus d ∧ N.region ⊆ (sectorPlus d)ᶜ) ∧
      ∀ r : ℝ, 0 < r → r ≤ 1/2 → (∀ z ∈ P.region, step r z = 0) ∧ (∀ z ∈ N.region, step r z = 1) := by
  let S := fun z : Pose => sin (2*z.2.2)
  have hc : Continuous S := by unfold S; fun_prop
  have hF : interiorChart ⊆ fundamental := fun _ h => ⟨h.1.le,h.2⟩
  have h₀ : target (π/4) ∈ interiorChart := by
    simp only [interiorChart,mem_setOf_eq,target]; constructor <;> linarith [pi_pos]
  have h₁ : target (3*π/4) ∈ interiorChart := by
    simp only [interiorChart,mem_setOf_eq,target]; constructor <;> linarith [pi_pos]
  have h₂ : 1/2 < S (target (π/4)) := by
    simp only [S,target,show 2*(π/4)=π/2 by ring,sin_pi_div_two]; norm_num
  have h₃ : S (target (3*π/4)) < -(1/2) := by
    simp only [S,target,show 2*(3*π/4)=π/2+π by ring,sin_add_pi,sin_pi_div_two]; norm_num
  obtain ⟨P,hP,hP'⟩ := choose_anchor
    (inter_mem (inter_mem hp (interior_open.mem_nhds h₀)) ((hc.tendsto _).eventually (lt_mem_nhds h₂)))
    (fun z hz => hF hz.1.2)
  obtain ⟨N,hN,hN'⟩ := choose_anchor
    (inter_mem (inter_mem hm (interior_open.mem_nhds h₁)) ((hc.tendsto _).eventually (gt_mem_nhds h₃)))
    (fun z hz => hF hz.1.2)
  have h₄ : ∀ z ∈ P.region, 1/2 < S z := fun _ hz => (hP' hz).2
  have h₅ : ∀ z ∈ N.region, S z < -(1/2) := fun _ hz => (hN' hz).2
  refine ⟨P,N,hP,hN,fun _ hz => (hP' hz).1.1,fun _ hz => (hN' hz).1.1,?_,?_,?_⟩
  · exact Set.disjoint_left.mpr (fun z hz hz' => by linarith [h₄ z hz,h₅ z hz'])
  · exact fun d hd => ⟨fun z hz => in_sector hd (hF (hP' hz).1.2) (h₄ z hz),
      fun z hz => out_sector hd (hF (hN' hz).1.2) (h₅ z hz)⟩
  · exact fun r hr hu => ⟨fun z hz => step_zero hr (hu.trans (h₄ z hz).le),
      fun z hz => step_one hr ((h₅ z hz).le.trans (neg_le_neg hu))⟩

end Trial
end Lift
end Vision
end BridgeSpectrum

