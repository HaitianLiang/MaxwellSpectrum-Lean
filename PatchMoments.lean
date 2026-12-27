import UniformDet
import MatrixJets

/-! Integrable uniform majorants on moving angular windows. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
open Pair.Rotating

namespace Sew
open scoped ENNReal

namespace Regularity
open Metric

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (B : PinnedGaussian μ)

def patchWeight (t a l : ℝ) (m : ℕ) (ω : Ω) :=
  (2^(m+1)*(1+detCost)) * ∫ u in patch l, inverseD B t a u (m+1) ω

def patchBound (t : ℝ) (m : ℕ) :=
  (2^(m+1)*(1+detCost)) * (4 * inverseBound t (m+1))

theorem cost_nn : 0 ≤ detCost := by unfold detCost entryCost trigCost; positivity

theorem weight_nn (t a l : ℝ) (m : ℕ) (ω : Ω) : 0 ≤ patchWeight B t a l m ω :=
  mul_nonneg (by have := cost_nn; positivity)
    (integral_nonneg fun u => inverse_nn B t a u (m+1) ω)

theorem weight_meas (t a l : ℝ) (m : ℕ) : Measurable (patchWeight B t a l m) := by
  have hm : Measurable (fun p : ℝ × Ω => inverseD B t a p.1 (m+1) p.2) :=
    (matrix_measurable B t a measurable_fst measurable_snd).det.inv.pow_const _
  exact measurable_const.mul hm.stronglyMeasurable.integral_prod_left'.measurable

variable [IsProbabilityMeasure μ]

theorem inverse_mean (hB : BridgeLaw B) {t : ℝ} (ht : 0 < t) (a l : ℝ) (m : ℕ) :
    (∫ ω, inverseD B t a l m ω ∂μ) ≤ inverseBound t m := by
  have he := inverse_estimate B hB ht a l m
  rw [← ofReal_integral_eq_lintegral_ofReal (inverse_integrable B hB ht a l m)
      (Eventually.of_forall (inverse_nn B t a l m))] at he
  exact (ENNReal.ofReal_le_ofReal_iff
    (add_nonneg (bound_pos ht _ _).le (tsum_nonneg (fun k => (seq_pos ht m k).le)))).mp he

theorem weight_spec (hB : BridgeLaw B) {t : ℝ} (ht : 0 < t) (a l : ℝ) (m : ℕ) :
    Integrable (patchWeight B t a l m) μ ∧
    (∫ ω, patchWeight B t a l m ω ∂μ) ≤ patchBound t m ∧
    ∀ᵐ ω ∂μ, ∀ v, |v-l| ≤ 1 → inverseD B t a v m ω ≤ patchWeight B t a l m ω := by
  let ν := (volume : Measure ℝ).restrict (patch l)
  letI : IsFiniteMeasure ν := by unfold ν patch; infer_instance
  let f := fun p : ℝ × Ω => inverseD B t a p.1 (m+1) p.2
  have hm : Measurable f := (matrix_measurable B t a measurable_fst measurable_snd).det.inv.pow_const _
  have hi : Integrable f (ν.prod μ) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨Eventually.of_forall
      (fun u => inverse_integrable B hB ht a u _), ?_⟩
    refine (integrable_const (inverseBound t (m+1))).mono'
      hm.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable ?_
    refine Eventually.of_forall fun u => ?_
    dsimp only [f]
    simp only [Real.norm_of_nonneg (inverse_nn B _ _ _ _ _),Real.norm_of_nonneg
      (integral_nonneg (inverse_nn B t a u (m+1)))]
    exact inverse_mean B hB ht a u _
  refine ⟨hi.integral_prod_right.const_mul _,?_,?_⟩
  · unfold patchWeight patchBound
    rw [integral_const_mul, ← integral_prod_symm f hi, integral_prod f hi]
    refine mul_le_mul_of_nonneg_left ?_ (by have := cost_nn; positivity)
    have e : (∫ _ in patch l, inverseBound t (m+1)) = 4 * inverseBound t (m+1) := by
      rw [setIntegral_const,patch_vol,smul_eq_mul]
    rw [← e]
    exact integral_mono hi.integral_prod_left (integrable_const _)
      (fun u => inverse_mean B hB ht a u (m+1))
  · filter_upwards [all_good B ht a,hi.prod_left_ae] with ω hω hI v hv
    exact near_inv (d := fun u => (matrix t a u (B.path ω)).det) m (fun u => (hω u).2.2)
      (det_le (hω v) (unit_trace (leg_continuous B t a v ω)))
      (le_add_of_nonneg_right cost_nn) (delta t a (B.cont ω) v) hv hI

end Regularity

end Sew

end Lift
end Vision
end BridgeSpectrum

