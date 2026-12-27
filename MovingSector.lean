import SectorCover

/-! Control the moving sector labels even at both sides of the periodic seam. -/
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

def jump : Pose := (0,0,π)

def copies (F : Pose → ℝ) (x : Pose) := F (x+jump) + F x + F (x+ -jump)

theorem copies_nn {F : Pose → ℝ} (h : ∀ x, 0 ≤ F x) (x : Pose) : 0 ≤ copies F x :=
  add_nonneg (add_nonneg (h _) (h _)) (h _)

theorem copies_total {F : Pose → ℝ} (hi : Integrable F) :
    Integrable (copies F) ∧ (∫ x, copies F x) = 3 * ∫ x, F x := by
  have hm (a : Pose) : Integrable (fun x => F (x+a)) :=
    ((translate_full a).integrable_comp hi.aestronglyMeasurable).mpr hi
  have he (a : Pose) : (∫ x, F (x+a)) = ∫ x, F x := by
    have h := integral_map (translate_full a).measurable.aemeasurable
      (show AEStronglyMeasurable F (volume.map (fun x => x+a)) by
        rw [(translate_full a).map_eq]; exact hi.aestronglyMeasurable)
    rw [(translate_full a).map_eq] at h
    exact h.symm
  have hj : Integrable (fun x => F (x+jump)+F x) := (hm jump).add hi
  refine ⟨hj.add (hm (-jump)),?_⟩
  unfold copies
  rw [integral_add hj (hm (-jump)),integral_add (hm jump) hi,he,he]
  ring

theorem plus_copy {x : Pose} {δ d : ℝ} (hδ : 0 < δ) (hd : |d-π/2| ≤ δ)
    (hx : x ∈ fundamental) (hs : x ∈ outsideᶜ) (hp : x ∈ sectorPlus d) :
    x ∈ cthickening δ (rim 0) ∨ x+ -jump ∈ cthickening δ (rim 0) := by
  have hs' : ¬ 2 ≤ 1+(x.1^2+x.2.1^2) := hs
  have hq : x.1^2+x.2.1^2 ≤ 1 := by linarith
  obtain ⟨hx₁,hx₂⟩ := hx
  by_cases h : x.2.2 ≤ π/2
  · left
    apply mem_cthickening_of_dist_le x x δ _ _ (by simpa using hδ.le)
    refine ⟨hq,?_⟩
    simp only [zone,abs_le,sub_zero]
    constructor <;> constructor <;> linarith [pi_pos]
  obtain ⟨j,hj⟩ := mem_iUnion.mp hp
  change d-π/2 < x.2.2-j*π ∧ x.2.2-j*π < π/2 at hj
  have hm : 1 ≤ j := by
    by_contra! hh
    have h' : (j:ℝ) ≤ 0 := by exact_mod_cast (show j ≤ 0 by omega)
    linarith [mul_nonpos_of_nonpos_of_nonneg h' pi_pos.le,hj.2]
  have h' : π-δ ≤ x.2.2 := by
    have hv : 1 ≤ (j:ℝ) := by exact_mod_cast hm
    linarith [mul_le_mul_of_nonneg_right hv pi_pos.le,hj.1,(abs_le.mp hd).1]
  right
  let y : Pose := (x.1,x.2.1,0)
  refine mem_cthickening_of_dist_le _ y _ _ ⟨hq,?_⟩ ?_
  · simp only [zone,y,abs_le]
    constructor <;> constructor <;> linarith [pi_pos]
  · simp [y,jump,dist_eq_norm,Prod.norm_def,Real.norm_eq_abs,abs_le]
    all_goals constructor <;> linarith

theorem minus_copy {x : Pose} {δ d : ℝ} (hδ : 0 < δ) (hd : |d-π/2| ≤ δ)
    (hx : x ∈ fundamental) (hs : x ∈ outsideᶜ) (hp : x ∉ sectorPlus d) :
    x ∈ cthickening δ (rim π) ∨ x+jump ∈ cthickening δ (rim π) := by
  have hs' : ¬ 2 ≤ 1+(x.1^2+x.2.1^2) := hs
  have hq : x.1^2+x.2.1^2 ≤ 1 := by linarith
  obtain ⟨hx₁,hx₂⟩ := hx
  by_cases h : π/2 ≤ x.2.2
  · left
    apply mem_cthickening_of_dist_le x x δ _ _ (by simpa using hδ.le)
    refine ⟨hq,?_⟩
    simp only [zone,abs_le]
    constructor <;> constructor <;> linarith [pi_pos]
  have h' : x.2.2 ≤ δ := by
    by_contra! hh
    apply hp
    refine mem_iUnion.mpr ⟨(0:ℤ),?_⟩
    change d-π/2 < x.2.2-((0:ℤ):ℝ)*π ∧ x.2.2-((0:ℤ):ℝ)*π < π/2
    simp only [Int.cast_zero,zero_mul,sub_zero]
    constructor <;> linarith [(abs_le.mp hd).2]
  right
  let y : Pose := (x.1,x.2.1,π)
  refine mem_cthickening_of_dist_le _ y _ _ ⟨hq,?_⟩ ?_
  · simp only [zone,y,abs_le]
    constructor <;> constructor <;> linarith [pi_pos]
  · simp [y,jump,dist_eq_norm,Prod.norm_def,Real.norm_eq_abs,abs_le]
    all_goals constructor <;> linarith

end Trial
end Lift
end Vision
end BridgeSpectrum
