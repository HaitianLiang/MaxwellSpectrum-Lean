import PlanePair
import ChartOrder

/-! Group pairs of winding numbers by their difference, then unfold the angular period. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
open Pair.Rotating

namespace Sew
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  (B : PinnedGaussian μ) [IsProbabilityMeasure μ] {K : Kernel Pose}

def pair (T d : ℝ) (S : Set ℝ) (j : ℤ) (x : ℝ) (q : Point) :=
  tag S x * (single B T 0 x q * single B T d (x-winding d j) q)

def density (T d : ℝ) (S : Set ℝ) (j : ℤ) (x : ℝ) :=
  kernel1 T x * kernel1 T (x-winding d j) *
    (tag S x * overlapAvg B T 0 x d (x-winding d j))

theorem pair_meas (T d : ℝ) (S : Set ℝ) (j : ℤ) (x : ℝ) :
    Measurable (pair B T d S j x) :=
  measurable_const.mul ((single_measurable B T 0 measurable_const measurable_id).mul
    (single_measurable B T d measurable_const measurable_id))

theorem density_meas (T d : ℝ) {S : Set ℝ} (hS : MeasurableSet S) (j : ℤ) :
    Measurable (density B T d S j) := by
  have h : Measurable (fun x => x-winding d j) := by fun_prop
  exact ((kernel1_measurable T).mul ((kernel1_measurable T).comp h)).mul
    ((tag_measurable hS).mul (overlap_measurable B T 0 d measurable_id h))

theorem integrate_pair {T : ℝ} (ht : 0 < T) (d : ℝ) (S : Set ℝ) (j : ℤ) (x : ℝ) :
    (∫⁻ q, pair B T d S j x q) = density B T d S j x := by
  have hm : Measurable (fun q => single B T 0 x q * single B T d (x-winding d j) q) :=
    (single_measurable B T 0 measurable_const measurable_id).mul
      (single_measurable B T d measurable_const measurable_id)
  unfold pair density
  rw [lintegral_const_mul _ hm,pair_integral B ht,mul_left_comm]

omit [IsProbabilityMeasure μ] in
theorem reindex (T d : ℝ) {S : Set ℝ} (hp : ∀ u, u+π ∈ S ↔ u ∈ S)
    (θ : ℝ) (q : Point) :
    tag S θ * (series B T 0 θ q * series B T d θ q) =
      ∑' j : ℤ, ∑' n : ℤ, pair B T d S j (winding θ n) q := by
  rw [series,series,← ENNReal.tsum_mul_right,← ENNReal.tsum_mul_left,ENNReal.tsum_comm
    (f := fun j n => pair B T d S j (winding θ n) q)]
  apply tsum_congr
  intro n
  rw [← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_left]
  rw [← (Equiv.subLeft n).tsum_eq (fun k : ℤ =>
    tag S θ * (single B T 0 (winding (θ-0) n) q * single B T d (winding (θ-d) k) q))]
  apply tsum_congr
  intro j
  have he : winding (θ-d) (n-j) = winding θ n - winding d j := by
    unfold winding; push_cast; ring
  rw [pair,tag_period hp,show (Equiv.subLeft n) j = n-j from rfl,he,sub_zero]

theorem sum_planes {T : ℝ} (ht : 0 < T) (d : ℝ) {S : Set ℝ}
    (hp : ∀ u, u+π ∈ S ↔ u ∈ S) (θ : ℝ) :
    (∫⁻ q, tag S θ * (series B T 0 θ q * series B T d θ q)) =
      ∑' j : ℤ, ∑' n : ℤ, density B T d S j (winding θ n) := by
  have h (j n : ℤ) := pair_meas B T d S j (winding θ n)
  simp_rw [reindex B T d hp]
  rw [lintegral_tsum (fun j => (Measurable.ennreal_tsum (h j)).aemeasurable)]
  apply tsum_congr
  intro j
  rw [lintegral_tsum (fun n => (h j n).aemeasurable)]
  exact tsum_congr fun n => integrate_pair B ht d S j (winding θ n)

theorem unroll {T : ℝ} (ht : 0 < T) (ht' : T ≤ 2)
    (hvol : K.vol = (volume : Measure Pose).restrict fundamental)
    (hK : Represents K B) (d : ℝ) {S : Set ℝ} (hS : MeasurableSet S)
    (hp : ∀ u, u+π ∈ S ↔ u ∈ S) :
    (∫⁻ z in angularSet S, K.weight T origin (target d) z ∂K.vol) =
      ∑' j : ℤ, ∫⁻ x, density B T d S j x := by
  rw [tagged_integral hvol ht d hS]
  have h (j n : ℤ) : Measurable (fun θ => density B T d S j (winding θ n)) :=
    (density_meas B T d hS j).comp (show Measurable (fun θ => winding θ n) by unfold winding; fun_prop)
  simp only [Kernel.weight,show origin = target 0 from rfl,hK T ht ht',sum_planes B ht d hp]
  rw [lintegral_tsum (fun j => (Measurable.ennreal_tsum (h j)).aemeasurable)]
  apply tsum_congr
  intro j
  rw [lintegral_tsum (fun n => (h j n).aemeasurable)]
  exact unfold_period _

end Sew

end Lift
end Vision
end BridgeSpectrum

