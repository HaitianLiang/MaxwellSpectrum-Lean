import MovingSector

/-! Bound the true weighted residual by the two finite covers without changing the sector convention. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
namespace Trial
open Pair
open Sew Sew.Regularity
open scoped ENNReal

open Metric Radial
variable {K : Kernel Pose} (p : Parameters K) (hK : SmoothKernel K)
    (f : smooth) (u v : ℝ) {U V : Set Pose}

theorem cut_nn (U : Set Pose) (x : Pose) :
    0 ≤ U.indicator (offset p f u) x := indicator_nonneg (fun _ _ => offset_nn _ _ _ _) _

include hK

theorem per_offset (x : Pose) : offset p f u (x+jump) = offset p f u x := by
  have hx : x+jump = translate x := by ext <;> simp [jump,translate]
  rw [hx]
  simp only [offset,(p.weight hK).period x,f.property.2.1 x]

theorem copies_offset {x : Pose} (hx : x ∈ U ∨ x+jump ∈ U ∨ x+ -jump ∈ U) :
    offset p f u x ≤ copies (U.indicator (offset p f u)) x := by
  let F := U.indicator (offset p f u)
  have hn (y : Pose) : 0 ≤ F y := cut_nn _ _ _ _ _
  change _ ≤ F (x+jump)+F x+F (x+ -jump)
  rcases hx with h|h|h
  · have he : F x = offset p f u x := indicator_of_mem h _
    linarith only [he,hn (x+jump),hn (x+ -jump)]
  · have he : F (x+jump) = offset p f u x := (indicator_of_mem h _).trans (per_offset p hK f u x)
    linarith only [he,hn x,hn (x+ -jump)]
  · have he : F (x+ -jump) = offset p f u x := by
      rw [show F (x+ -jump) = offset p f u (x+ -jump) from indicator_of_mem h _,
        ← per_offset p hK f u (x+ -jump),neg_add_cancel_right]
    linarith only [he,hn (x+jump),hn x]

theorem cover_cost (hu : IsCompact U) (hv : IsCompact V)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hU : cthickening α (rim 0) ⊆ U)
    (hV : cthickening β (rim π) ⊆ V) (hd : |p.angle-π/2| ≤ min α β) :
    (∫ x, slabCost p f u v x ∂base) ≤
      3 * (∫ x in U, offset p f u x) + 3 * (∫ x in V, offset p f v x) := by
  let F := U.indicator (offset p f u)
  let G := V.indicator (offset p f v)
  obtain ⟨hi,hi'⟩ := copies_total
    (((offset_cont p hK f u).continuousOn.integrableOn_compact hu).integrable_indicator hu.measurableSet)
  obtain ⟨hj,hj'⟩ := copies_total
    (((offset_cont p hK f v).continuousOn.integrableOn_compact hv).integrable_indicator hv.measurableSet)
  have hn (x : Pose) : 0 ≤ copies F x := copies_nn (cut_nn _ _ _ _) _
  have hm (x : Pose) : 0 ≤ copies G x := copies_nn (cut_nn _ _ _ _) _
  have he : (∫ x, slabCost p f u v x ∂base) ≤ ∫ x, copies F x + copies G x := by
    refine le_trans (setIntegral_mono_on (s := fundamental) (μ := volume)
      (slab_int p f u v hK) (hi.add hj).integrableOn fundamental_measurable ?_)
      (setIntegral_le_integral (hi.add hj) (Eventually.of_forall fun x => add_nonneg (hn x) (hm x)))
    intro x hx
    change slabCost p f u v x ≤ copies F x + copies G x
    by_cases hs : x ∈ outsideᶜ
    · by_cases hp : x ∈ sectorPlus p.angle
      · have h : x ∈ U ∨ x+jump ∈ U ∨ x+ -jump ∈ U :=
          (plus_copy hα (hd.trans (min_le_left _ _)) hx hs hp).imp (fun hz => hU hz) (fun hz => Or.inr (hU hz))
        have he : slabCost p f u v x = offset p f u x := by
          simp [slabCost,residualSq,hs,targetMean,hp,offset]
        rw [he]
        exact (copies_offset p hK f u h).trans (le_add_of_nonneg_right (hm x))
      · have h : x ∈ V ∨ x+jump ∈ V ∨ x+ -jump ∈ V :=
          (minus_copy hβ (hd.trans (min_le_right _ _)) hx hs hp).imp (fun hz => hV hz) (fun hz => Or.inl (hV hz))
        have he : slabCost p f u v x = offset p f v x := by
          simp [slabCost,residualSq,hs,targetMean,hp,offset]
        rw [he]
        exact (copies_offset p hK f v h).trans (le_add_of_nonneg_left (hn x))
    · have he : slabCost p f u v x = 0 := by rw [slabCost,residualSq,indicator_of_not_mem hs,mul_zero]
      rw [he]
      exact add_nonneg (hn x) (hm x)
  unfold F G at he
  rw [integral_add hi hj,hi',hj',integral_indicator hu.measurableSet,
    integral_indicator hv.measurableSet] at he
  exact he

end Trial
end Lift
end Vision
end BridgeSpectrum
