import LongWind

/-! Exact normalization of the full angular marginal by a double series of nonnegative terms. -/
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

open Pair.Rotating
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (B : PinnedGaussian μ)
    {t d : ℝ}

def massUnit (t : ℝ) := π*t^2*exp ((π/2)^2/t)
theorem unit_pos (ht : 0 < t) : 0 < massUnit t := by unfold massUnit; positivity

def pairedSlice (t a x b y : ℝ) :=
  ∫⁻ q : Point, series B t a x q * series B t b y q

omit [IsProbabilityMeasure μ] in
theorem slice_swap (t a x b y : ℝ) : pairedSlice B t a x b y = pairedSlice B t b y a x := by
  apply lintegral_congr
  intro q
  exact mul_comm _ _

omit [IsProbabilityMeasure μ] in
theorem slice_period (t a x b y : ℝ) :
    pairedSlice B t a (x+π) b y = pairedSlice B t a x b y := by
  simp only [pairedSlice,series_period]

omit [IsProbabilityMeasure μ] in
theorem paired_positive (t a d b r : ℝ) (j k : ℤ) : 0 ≤ windTerm B t a d b r j k :=
  mul_nonneg (exp_pos _).le (integral_nonneg fun z => joint_nn B _ _ _ _ _ z)

omit [IsProbabilityMeasure μ] in
theorem winds_nn (t a d b r : ℝ) : 0 ≤ winds B t a d b r :=
  tsum_nonneg fun j => mul_nonneg (exp_pos _).le (tsum_nonneg fun k => paired_positive B _ _ _ _ _ j k)

theorem unit_term (ht : 0 < t) (hu : t ≤ 1) (hd : |d-π/2| ≤ 1/16)
    (a b r : ℝ) (j k : ℤ) :
    ENNReal.ofReal (massUnit t) *
      (∫⁻ q, single B t a (winding d j) q * single B t b (winding r k) q) =
    ENNReal.ofReal (exp (((π/2)^2-d^2-r^2)/t)) * (ENNReal.ofReal (exp (cost (t/2) d j)) *
      ENNReal.ofReal (windTerm B t a d b r j k)) := by
  rw [pair_integral B ht,gate_overlap B ht hu hd j,kernel1,kernel1,windTerm,
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (unit_pos ht).le,← ENNReal.ofReal_mul (exp_pos _).le,
    ← ENNReal.ofReal_mul (exp_pos _).le]
  congr 1
  have he : exp ((π/2)^2/t) * exp (-(winding d j)^2/t) * exp (-(winding r k)^2/t) =
      exp (((π/2)^2-d^2-r^2)/t) * exp (cost (t/2) d j) * exp (cost (t/2) r k) := by
    simp only [← exp_add,cost]
    congr 1
    field_simp; ring
  let x := gateAvg B t a (winding d j) b (winding r k)
  have hp : √(π*t) ≠ 0 := by positivity
  rw [massUnit]
  calc
    _ = (exp ((π/2)^2/t) * exp (-(winding d j)^2/t) * exp (-(winding r k)^2/t))*x := by
      unfold x
      field_simp
      ring_nf
      rw [sq_sqrt pi_pos.le,sq_sqrt ht.le]
      ring
    _ = _ := by rw [he]; unfold x; ring

theorem slice_exact (ht : 0 < t) (hu : t ≤ 1) {v r : ℝ}
    (hd : |π/2-t*v-π/2| ≤ 1/16) (hr : |r| ≤ 1/2) (a b : ℝ) :
    ENNReal.ofReal (massUnit t) * pairedSlice B t a (a+(π/2-t*v)) b (b+r) =
      ENNReal.ofReal (exp (((π/2)^2-(π/2-t*v)^2-r^2)/t) * winds B t a (π/2-t*v) b r) := by
  let d := π/2-t*v
  have hm (j k : ℤ) : Measurable (fun q => single B t a (winding d j) q *
      single B t b (winding r k) q) :=
    (single_measurable B _ _ measurable_const measurable_id).mul
      (single_measurable B _ _ measurable_const measurable_id)
  have hi (j : ℤ) : Summable (windTerm B t a d b r j) :=
    Summable.of_norm_bounded _ (decay_sum.mul_right _) (wind_major B ht hu hd hr a b j)
  have hn (j : ℤ) : 0 ≤ windOuter B t a d b r j :=
    mul_nonneg (exp_pos _).le (tsum_nonneg (paired_positive B t a d b r j))
  unfold pairedSlice series
  simp only [add_sub_cancel_left,← ENNReal.tsum_mul_right]
  simp only [← ENNReal.tsum_mul_left]
  rw [lintegral_tsum (fun j => (Measurable.ennreal_tsum (hm j)).aemeasurable),
    ← ENNReal.tsum_mul_left,ENNReal.ofReal_mul (exp_pos _).le,winds,
    ENNReal.ofReal_tsum_of_nonneg hn (outer_sum B ht hu hd hr a b),← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro j
  rw [lintegral_tsum (fun k => (hm j k).aemeasurable),← ENNReal.tsum_mul_left,
    windOuter,ENNReal.ofReal_mul (exp_pos _).le,windInner,
    ENNReal.ofReal_tsum_of_nonneg (paired_positive B t a d b r j) (hi j),
    ← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_left]
  exact tsum_congr fun k => unit_term B ht hu hd a b r j k

end Trial
end Lift
end Vision
end BridgeSpectrum
