import WienerLimit
import InverseMoments

/-! Finite density and normalized midpoint law for every positive time without regularity of the transition series. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
open Pair.Rotating

namespace Sew
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (B : PinnedGaussian μ)

theorem amp_bound {D T : ℝ} (hd : 0 < D) (ht : 0 < T) :
    1/(π*T*√D) ≤ 1/(π*T)*(1+D⁻¹) := by
  have h : (√D)⁻¹ ≤ 1+D⁻¹ := by
    rw [← one_div,div_le_iff₀ (sqrt_pos.mpr hd)]
    apply le_of_mul_le_mul_right _ (sqrt_pos.mpr hd)
    rw [mul_assoc,mul_self_sqrt hd.le,add_mul,inv_mul_cancel₀ hd.ne']
    nlinarith [sq_sqrt hd.le,sq_nonneg (√D-1)]
  rw [← div_div,div_eq_mul_inv (1/(π*T))]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem center_bound (hB : BridgeLaw B) {T : ℝ} (ht : 0 < T) (a l : ℝ) :
    averaged B T a l (0,0) ≤ ENNReal.ofReal (1/(π*T)) *
      (1 + ENNReal.ofReal (inverseBound (T/2) 1)) := by
  let g := fun ω => ENNReal.ofReal (inverseD B (T/2) a l 1 ω)
  have hg : Measurable g := (inverse_meas B _ _ _ _).ennreal_ofReal
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal (1/(π*T)) * (1+g ω) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [matrix_good B (half_pos ht) a l] with ω hw
      have hi : 0 ≤ (matrix (T/2) a l (B.path ω)).det⁻¹ := inv_nonneg.mpr hw.2.2.le
      have he := ENNReal.ofReal_le_ofReal (amp_bound hw.2.2 ht)
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add zero_le_one hi,
        ENNReal.ofReal_one] at he
      simpa [plane,spatial,quadratic,g,inverseD] using he
    _ ≤ _ := by
      rw [lintegral_const_mul _ (measurable_const.add hg),lintegral_add_left measurable_const,
        lintegral_const,measure_univ,mul_one]
      exact mul_le_mul_left' (add_le_add le_rfl (inverse_estimate B hB (half_pos ht) a l 1)) _

theorem finite_series (hB : BridgeLaw B) {T : ℝ} (ht : 0 < T) (a x : ℝ) (q : Point) :
    series B T a x q ≠ ⊤ := by
  have hf := angular_finite ht (x-a)
  let C := ENNReal.ofReal (1/(π*T)) * (1 + ENNReal.ofReal (inverseBound (T/2) 1))
  have hc : C ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,ENNReal.ofReal_ne_top⟩)
  apply ne_top_of_le_ne_top (ENNReal.mul_ne_top hf hc)
  refine (peak_bound B ht a x q).trans ?_
  rw [← ENNReal.tsum_mul_right]
  exact ENNReal.tsum_le_tsum fun j => mul_le_mul_left' (center_bound B hB ht a _) _

theorem transition_all (hB : BridgeLaw B) {t : ℝ} (ht : 0 < t) (p z : Pose) :
    transition B t p z ∈ Ioo 0 ⊤ :=
  ⟨transition_pos B ht _ _,lt_top_iff_ne_top.mpr (finite_series B hB (by positivity : 0 < 2*t) _ _ _)⟩

theorem probability_all (hB : BridgeLaw B) {T : ℝ} (ht : 0 < T) (d : ℝ) :
    IsProbabilityMeasure (law B T d) := by
  constructor
  have h := transition_all B hB ht origin (target d)
  rw [law,Measure.smul_apply,smul_eq_mul,two_leg B hB ht d,
    ENNReal.inv_mul_cancel h.1.ne' h.2.ne]

theorem wiener_all_times (A : Wiener μ) :
    EndpointModel A ∧
    (∀ t, 0 < t → ∀ p z, transition (pinned A) t p z ∈ Ioo 0 ⊤) ∧
    ∀ T, 0 < T → ∀ d, IsProbabilityMeasure (law (pinned A) T d) :=
  ⟨endpoint_model A,fun _ ht => transition_all _ (pinned_law A) ht,
    fun _ ht => probability_all _ (pinned_law A) ht⟩

end Sew

end Lift
end Vision
end BridgeSpectrum

