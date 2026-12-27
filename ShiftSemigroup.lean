import ShiftUnfold
import PairIdentity
import ExplicitKernel

/-! Equal-time Chapman-Kolmogorov identity for the visual heat kernel at arbitrary angular and spatial displacement. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
open Pair.Rotating

namespace Sew
open scoped ENNReal

namespace Offset

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  (B : PinnedGaussian μ) [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem glue (T a b : ℝ) (j : ℤ) (z : ℝ × Ω × Ω) (x : ℝ)
    (hx : x = center T (winding (b-a) j) z.1) :
    matrix T a (winding (b-a) j) (paste B z) =
    midM (matrix (T/2) a x (B.path z.2.1))
      (matrix (T/2) b (x-winding (b-a) j) (B.path z.2.2)) := by
  have hs : √(T/2) = √T*√(1/2) := by
    rw [show T/2 = (1/2)*T by ring,sqrt_mul (by norm_num),mul_comm]
  unfold matrix
  rw [← cov_period (angle (T/2) b (x-winding (b-a) j) (B.path z.2.2)) j]
  have hc : Continuous (angle T a (winding (b-a) j) (paste B z)) := by
    have := paste_continuous B z
    unfold angle; fun_prop
  apply split_covariance hc
  · intro u hu
    change angle T a _ (paste B z) u = _
    rw [angle,paste,if_pos hu.2,angle,half,hx,center,hs]; ring
  · intro u hu
    change angle T a _ (paste B z) u = _
    rw [angle,paste_right B z hu.1,angle,half,hx,center,hs,winding]; ring

theorem single_eq (hB : BridgeLaw B) {T : ℝ} (ht : 0 < T) (a b : ℝ) (p : Point) (j : ℤ) :
    (∫⁻ x, coeff B p T a b j x) = single B (2*T) a (winding (b-a) j) p := by
  let l := winding (b-a) j
  have h : Measurable (fun x => x-winding (b-a) j) := by fun_prop
  have hm : Measurable (plane (joined B) (2*T) a l p) :=
    plane_measurable _ _ _ measurable_const measurable_const measurable_id
  unfold coeff
  rw [normal_integral ht (winding (b-a) j)
    (g := fun x => overlapAvg B p T a x b (x-winding (b-a) j))
    (overlap_measurable B p T a b measurable_id h),prefactor_eq,single,← joined_average B hB,
    averaged]
  have hu : (∫⁻ x, plane (joined B) (2*T) a l p x ∂space μ) =
      ∫⁻ v, ∫⁻ z, plane (joined B) (2*T) a l p (v,z) ∂μ.prod μ ∂midLaw :=
    lintegral_prod _ hm.aemeasurable
  rw [hu]
  congr 1
  apply lintegral_congr
  intro v
  apply lintegral_congr
  intro z
  change pdf (2*T) _ p = pdf (2*T) (matrix (2*T/2) a (winding (b-a) j) (paste B (v,z))) p
  rw [show 2*T/2=T by ring,glue B T a b j (v,z) _ rfl]

theorem two_steps (hB : BridgeLaw B) {T : ℝ} (ht : 0 < T) (a : ℝ) (z : Pose) :
    (∫⁻ y, transition B (T/2) (target a) y * transition B (T/2) z y ∂base) =
      transition B T (target a) z := by
  obtain ⟨x,y,b⟩ := z
  change (∫⁻ w, transition B (T/2) (target a) w * transition B (T/2) (pose (x,y) b) w ∂base) = _
  rw [unfold_product B (x,y) ht a b]
  simp only [single_eq B hB ht,transition,target,sub_zero,series]

theorem half_integral (hB : BridgeLaw B) (hs : Twice B) {T : ℝ} (ht : 0 < T) (d : ℝ) (z : Pose) :
    (∫ y, profile B (T/2) d y ∂base.withDensity (transition B (T/2) z)) = profile B T d z := by
  have he (t : ℝ) (y : Pose) : profile B t d y = (transition B t (target d) y).toReal := by
    simp [profile,transition,target]
  have hm := (hs (T/2) (half_pos ht) d).continuous.measurable
  have hn : ∀ y, 0 ≤ profile B (T/2) d y := fun y => ENNReal.toReal_nonneg
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hn) hm.aestronglyMeasurable,
    lintegral_withDensity_eq_lintegral_mul _ (transition_meas B _ _) hm.ennreal_ofReal,he,
    ← two_steps B hB ht d z]
  congr 1
  apply lintegral_congr
  intro y
  simp only [Pi.mul_apply]
  rw [he,ENNReal.ofReal_toReal (transition_finite B hs (half_pos ht) _ _),mul_comm]

end Offset

end Sew

end Lift
end Vision
end BridgeSpectrum

