import ShiftAverage
import RawDensity

/-! Unfolding the two winding sums with a displaced endpoint and arbitrary starting angle. -/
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
  (B : PinnedGaussian μ) [IsProbabilityMeasure μ] (p : Point)

def term (T a b : ℝ) (j : ℤ) (x : ℝ) (q : Point) :=
  single B T a x q * single B T b (x-winding (b-a) j) (q-p)

def coeff (T a b : ℝ) (j : ℤ) (x : ℝ) :=
  kernel1 T x * kernel1 T (x-winding (b-a) j) * overlapAvg B p T a x b (x-winding (b-a) j)

theorem term_meas (T a b : ℝ) (j : ℤ) (x : ℝ) :
    Measurable (term B p T a b j x) :=
  (single_measurable B T a measurable_const measurable_id).mul
    (single_measurable B T b measurable_const (measurable_id.sub measurable_const))

theorem coeff_meas (T a b : ℝ) (j : ℤ) : Measurable (coeff B p T a b j) := by
  have h : Measurable (fun x => x-winding (b-a) j) := by fun_prop
  exact ((kernel1_measurable T).mul ((kernel1_measurable T).comp h)).mul
    (overlap_measurable B p T a b measurable_id h)

omit [IsProbabilityMeasure μ] in
theorem reindex (T a b θ : ℝ) (q : Point) :
    series B T a θ q * series B T b θ (q-p) =
      ∑' j : ℤ, ∑' n : ℤ, term B p T a b j (winding θ n-a) q := by
  rw [series,series,← ENNReal.tsum_mul_right,ENNReal.tsum_comm
    (f := fun j n => term B p T a b j (winding θ n-a) q)]
  apply tsum_congr
  intro n
  rw [← ENNReal.tsum_mul_left,← (Equiv.subLeft n).tsum_eq (fun k : ℤ =>
    single B T a (winding (θ-a) n) q * single B T b (winding (θ-b) k) (q-p))]
  apply tsum_congr
  intro j
  have e : winding (θ-a) n = winding θ n-a := by unfold winding; ring
  have he : winding (θ-b) (n-j) = winding θ n-a - winding (b-a) j := by
    unfold winding; push_cast; ring
  rw [term,show (Equiv.subLeft n) j = n-j from rfl,he,e]

theorem plane_sum {T : ℝ} (ht : 0 < T) (a b θ : ℝ) :
    (∫⁻ q, series B T a θ q * series B T b θ (q-p)) =
      ∑' j : ℤ, ∑' n : ℤ, coeff B p T a b j (winding θ n-a) := by
  have h (j n : ℤ) := term_meas B p T a b j (winding θ n-a)
  simp_rw [reindex B p T a b θ]
  rw [lintegral_tsum (fun j => (Measurable.ennreal_tsum (h j)).aemeasurable)]
  apply tsum_congr
  intro j
  rw [lintegral_tsum (fun n => (h j n).aemeasurable)]
  exact tsum_congr fun n => pair_integral B p ht a _ b _

theorem unfold_product {T : ℝ} (ht : 0 < T) (a b : ℝ) :
    (∫⁻ y, transition B (T/2) (target a) y * transition B (T/2) (pose p b) y ∂base) =
      ∑' j : ℤ, ∫⁻ x, coeff B p T a b j x := by
  rw [change_chart ((transition_meas B _ _).mul (transition_meas B _ _))]
  have he (θ : ℝ) (q : Point) :
      transition B (T/2) (pose p b) (pose q θ) = series B T b θ (q-p) := by
    change series B (2*(T/2)) b θ (q-p) = _
    rw [show 2*(T/2)=T by ring]
  simp only [series_chart,he,plane_sum B p ht]
  have hm (j n : ℤ) : Measurable (fun θ => coeff B p T a b j (winding θ n-a)) :=
    (coeff_meas B p T a b j).comp (show Measurable (fun θ => winding θ n-a) by unfold winding; fun_prop)
  rw [lintegral_tsum (fun j => (Measurable.ennreal_tsum (hm j)).aemeasurable)]
  apply tsum_congr
  intro j
  rw [lintegral_tsum (fun n => (hm j n).aemeasurable)]
  exact (unfold_period (fun x => coeff B p T a b j (x-a))).trans
    (lintegral_sub_right_eq_self (coeff B p T a b j) a)

end Offset

end Sew

end Lift
end Vision
end BridgeSpectrum

