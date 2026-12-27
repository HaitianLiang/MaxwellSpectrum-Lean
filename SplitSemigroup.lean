import SplitMatrix
import SplitUnfold

/-! Unequal-time heat kernel identity and its action on a positive-time kernel. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
open Pair.Rotating
namespace Sew
open scoped ENNReal
namespace Cut
open Offset

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  (B : PinnedGaussian μ) [IsProbabilityMeasure μ]

theorem single_eq (C : Ratio) (hB : BridgeLaw B) {T : ℝ} (ht : 0 < T) (a b : ℝ) (p : Point) (j : ℤ) :
    (∫⁻ x, coeff C B p T a b j x) = single B (2*T) a (winding (b-a) j) p := by
  let l := winding (b-a) j
  have h : Measurable (fun x => x-winding (b-a) j) := by fun_prop
  have hm : Measurable (plane (joined C B hB) (2*T) a l p) :=
    plane_measurable _ _ _ measurable_const measurable_const measurable_id
  unfold coeff
  rw [normal_integral C ht (winding (b-a) j)
    (g := fun x => overlapAvg C B p T a x b (x-winding (b-a) j))
    (overlap_measurable C B p T a b measurable_id h),single,← average_eq C B hB,
    averaged]
  have hu : (∫⁻ x, plane (joined C B hB) (2*T) a l p x ∂law μ) =
      ∫⁻ v, ∫⁻ z, plane (joined C B hB) (2*T) a l p (v,z) ∂μ.prod μ ∂stdLaw :=
    lintegral_prod _ hm.aemeasurable
  rw [hu]
  congr 1
  apply lintegral_congr
  intro v
  apply lintegral_congr
  intro z
  change pdf (2*T) _ p = pdf (2*T) (matrix (2*T/2) a (winding (b-a) j) (paste C B (v,z))) p
  rw [show 2*T/2=T by ring,glue C B ht a b j (v,z) _ rfl]


theorem bridge_steps (hB : BridgeLaw B) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (a : ℝ) (z : Pose) :
    (∫⁻ y, transition B s (target a) y * transition B t z y ∂base) =
      transition B (s+t) (target a) z := by
  have hp := add_pos hs ht
  let C : Ratio := ⟨s/(s+t),t/(s+t),div_pos hs hp,div_pos ht hp,
    by rw [← add_div,div_self hp.ne']⟩
  have e : (s+t)*C.r=s := mul_div_cancel₀ _ hp.ne'
  have f : (s+t)*C.h=t := mul_div_cancel₀ _ hp.ne'
  obtain ⟨x,y,b⟩ := z
  have h := unfold_product C B (x,y) hp a b
  rw [e,f] at h
  change (∫⁻ w, transition B s (target a) w * transition B t (pose (x,y) b) w ∂base) = _
  rw [h]
  simp only [single_eq B C hB hp,transition,target,sub_zero,series]

theorem action (hB : BridgeLaw B) (hs : Twice B) {s t : ℝ} (hs' : 0 < s) (ht : 0 < t) (d : ℝ) (z : Pose) :
    (∫ y, profile B s d y ∂base.withDensity (transition B t z)) = profile B (s+t) d z := by
  have he (t : ℝ) (y : Pose) : profile B t d y = (transition B t (target d) y).toReal := by
    simp [profile,transition,target]
  have hm := (hs s hs' d).continuous.measurable
  have hn : ∀ y, 0 ≤ profile B s d y := fun y => ENNReal.toReal_nonneg
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hn) hm.aestronglyMeasurable,
    lintegral_withDensity_eq_lintegral_mul _ (transition_meas B _ _) hm.ennreal_ofReal,he,
    ← bridge_steps B hB hs' ht d z]
  congr 1
  apply lintegral_congr
  intro y
  simp only [Pi.mul_apply]
  rw [he,ENNReal.ofReal_toReal (transition_finite B hs hs' _ _),mul_comm]

end Cut
end Sew
end Lift
end Vision
end BridgeSpectrum
