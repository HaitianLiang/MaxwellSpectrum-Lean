import RoadBox

/-! Finite integration over a whole limiting sector and a fixed neighborhood of its two ends. -/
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

def rim (a : ℝ) := {x : Pose | x.1^2+x.2.1^2 ≤ 1 ∧ zone a x.2.2}

theorem compact_rim (a : ℝ) : IsCompact (rim a) := by
  have hc : IsClosed (rim a) :=
    (isClosed_le (show Continuous (fun x : Pose => x.1^2+x.2.1^2) by fun_prop)
      continuous_const).inter ((isClosed_le (show Continuous (fun x : Pose => |x.2.2-a|)
        by fun_prop) continuous_const).inter
        (isClosed_le (show Continuous (fun x : Pose => |x.2.2-π/2|) by fun_prop) continuous_const))
  apply (isCompact_closedBall (0:Pose) π).of_isClosed_subset hc
  intro x hx
  have hv := zone_range hx.2
  have hw := hx.1
  rw [mem_closedBall,dist_zero_right,Prod.norm_def,Prod.norm_def]
  simp only [Real.norm_eq_abs,max_le_iff,abs_le]
  constructor
  · constructor <;> nlinarith [pi_gt_three,sq_nonneg x.2.1]
  constructor
  · constructor <;> nlinarith [pi_gt_three,sq_nonneg x.1]
  exact ⟨(neg_nonpos.mpr pi_pos.le).trans hv.1,hv.2⟩

theorem integral_cover {ι : Type*} [Fintype ι] (V : ι → Set Pose) (hV : ∀ i, IsCompact (V i))
    {F : Pose → ℝ} (hc : Continuous F) (hn : ∀ x, 0 ≤ F x) :
    (∫ x in ⋃ i, V i, F x) ≤ ∑ i, ∫ x in V i, F x := by
  classical
  let G := fun i => (V i).indicator F
  have hi (i : ι) : Integrable (G i) :=
    (hc.continuousOn.integrableOn_compact (hV i)).integrable_indicator (hV i).measurableSet
  have hh := isCompact_iUnion hV
  have hg := integrable_finset_sum (μ := (volume : Measure Pose)) Finset.univ (f := G)
    (fun i _ => hi i)
  refine le_trans (setIntegral_mono_on (hc.continuousOn.integrableOn_compact hh)
    hg.integrableOn hh.measurableSet ?_) ?_
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    refine le_trans (le_of_eq (indicator_of_mem hi F).symm) ?_
    exact Finset.single_le_sum (f := fun j => G j x)
      (fun _ _ => indicator_nonneg (fun y _ => hn y) _) (Finset.mem_univ i)
  refine (setIntegral_le_integral hg (Eventually.of_forall fun _ =>
    Finset.sum_nonneg fun _ _ => indicator_nonneg (fun y _ => hn y) _)).trans ?_
  rw [integral_finset_sum _ (fun i _ => hi i)]
  exact le_of_eq (Finset.sum_congr rfl fun i _ => integral_indicator (hV i).measurableSet)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Wiener μ)

theorem sector_cover {a ε : ℝ} (he : 0 < ε) (ha : a = 0 ∨ a = π) :
    ∃ (U : Set Pose) (δ C : ℝ), IsCompact U ∧ 0 < δ ∧ 0 ≤ C ∧
      cthickening δ (rim a) ⊆ U ∧
      ∀ (p : Parameters (visionKernel A)) {R : ℝ}, p.T ≤ 1 → |p.tilt| ≤ R →
      ∀ f : smooth, (∫ y in U, offset p f (wellMean ε a f) y) ≤
        C * roadCost R ε p.T * dirichlet p f := by
  classical
  let B := fun x : rim a => neighborhood Hbox ε x.val
  have h (x : rim a) : x.val ∈ interior (B x) :=
    mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _
      (radius_spec Hbox_pos he (zone_room x.property.2)).1)
  obtain ⟨I,hI⟩ := (compact_rim a).elim_finite_subcover (fun x => interior (B x))
    (fun _ => isOpen_interior) (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,h ⟨x,hx⟩⟩)
  let V := fun i : I => B i.val
  let U := ⋃ i, V i
  have hV (i : I) : IsCompact (V i) := isCompact_closedBall _ _
  have hs : rim a ⊆ interior U := by
    intro x hx
    obtain ⟨y,hy,hm⟩ := mem_iUnion₂.mp (hI hx)
    exact interior_mono (subset_iUnion V (⟨y,hy⟩ : I)) hm
  obtain ⟨δ,hδ,hu⟩ := (compact_rim a).exists_cthickening_subset_open isOpen_interior hs
  choose C hC h' using fun i : I => road_box A he ha i.val.property.2
  refine ⟨U,δ,∑ i, C i,isCompact_iUnion hV,hδ,Finset.sum_nonneg fun i _ => (hC i).le,
    hu.trans interior_subset,?_⟩
  intro p R ht hr f
  refine (integral_cover V hV (offset_cont p (smooth_explicit _ _) f (wellMean ε a f))
    (offset_nn p f _)).trans ?_
  rw [Finset.sum_mul,Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => h' i p ht hr f

end Trial
end Lift
end Vision
end BridgeSpectrum
