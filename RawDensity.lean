import DensitySew
import SingleLaw

/-! An exact sector integral for the unnormalized product without a kernel, derivative or semigroup assumption. -/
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
  (B : PinnedGaussian μ) [IsProbabilityMeasure μ]

def paired (T d : ℝ) : Measure Pose := base.withDensity (fun z =>
  transition B (T/2) origin z * transition B (T/2) (target d) z)

def law (T d : ℝ) : Measure Pose := (paired B T d univ)⁻¹ • paired B T d

omit [IsProbabilityMeasure μ] in
theorem series_chart (T a x : ℝ) (q : Point) :
    transition B (T/2) (target a) (pose q x) = series B T a x q := by
  change series B (2*(T/2)) a x (q.1-0,q.2-0) = _
  simp [show 2*(T/2) = T by ring]

theorem pair_unroll {T : ℝ} (ht : 0 < T) (d : ℝ) {S : Set ℝ}
    (hS : MeasurableSet S) (hp : ∀ u, u+π ∈ S ↔ u ∈ S) :
    paired B T d (angularSet S) = ∑' j : ℤ, ∫⁻ x, density B T d S j x := by
  let f := fun z => transition B (T/2) origin z * transition B (T/2) (target d) z
  have hm : Measurable f := (transition_meas B _ _).mul (transition_meas B _ _)
  have he : (angularSet S).indicator f = fun z : Pose => tag S z.2.2 * f z := by
    ext z
    by_cases h : z.2.2 ∈ S <;> simp [angularSet,tag,h]
  rw [paired,withDensity_apply _ (angularSet_measurable hS),
    ← lintegral_indicator (angularSet_measurable hS)]
  change (∫⁻ z, (angularSet S).indicator f z ∂base) = _
  rw [change_chart (hm.indicator (angularSet_measurable hS)),he]
  have h (j n : ℤ) : Measurable (fun θ => density B T d S j (winding θ n)) :=
    (density_meas B T d hS j).comp (show Measurable (fun θ => winding θ n) by unfold winding; fun_prop)
  change (∫⁻ θ in Ico 0 π, ∫⁻ q : Point, tag S θ * f (pose q θ)) = _
  simp only [f,show origin = target 0 from rfl,series_chart,sum_planes B ht d hp]
  rw [lintegral_tsum (fun j => (Measurable.ennreal_tsum (h j)).aemeasurable)]
  apply tsum_congr
  intro j
  rw [lintegral_tsum (fun n => (h j n).aemeasurable)]
  exact unfold_period _

theorem individual_finite {T d : ℝ} (ht : 0 < T) (ht' : T ≤ 1) (ha : |d-π/2| ≤ 1/16)
    {S : Set ℝ} (hS : MeasurableSet S) (j : ℤ) :
    (∫⁻ x, density B T d S j x) ≠ ⊤ := by
  let N := (joined B).noise
  have hm : Measurable (fun z => contribution T d j S (paste B z)) := N.measurable_term T d j hS
  have hi : Integrable (fun z => contribution T d j S (paste B z)) (space μ) := by
    apply (N.major_int j).mono' hm.aestronglyMeasurable
    filter_upwards [N.uniform_score ht.le ht' ha j] with z hz
    rw [Real.norm_eq_abs,abs_of_nonneg (contribution_bounds T d j S _).1]
    exact (contribution_bounds T d j S _).2.trans hz
  have hn : 0 ≤ᶠ[ae (space μ)] (fun z => contribution T d j S (paste B z) / T) :=
    Eventually.of_forall fun z => div_nonneg (contribution_bounds T d j S _).1 ht.le
  rw [glue_sector B ht d hS j,← ofReal_integral_eq_lintegral_ofReal (hi.div_const T) hn]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

theorem event_mass {T d : ℝ} (ht : 0 < T) (ht' : T ≤ 1) (ha : |d-π/2| ≤ 1/16)
    {S : Set ℝ} (hS : MeasurableSet S) (hp : ∀ u, u+π ∈ S ↔ u ∈ S) :
    (paired B T d).real (angularSet S) = (joined B).noise.raw T d S / (T*√(2*π*T)) := by
  rw [measureReal_def,pair_unroll B ht d hS hp,
    ENNReal.tsum_toReal_eq (individual_finite B ht ht' ha hS),Noise.raw,← tsum_div_const]
  exact tsum_congr (glue_real B ht d hS)

theorem scaled_event {T d : ℝ} (ht : 0 < T) (ht' : T ≤ 1) (ha : |d-π/2| ≤ 1/16)
    (b : Bool) :
    (T*√(2*π*T)/gaussian T d) * (paired B T d).real (angularSet (sector d b)) =
      (joined B).noise.scaled T d b := by
  rw [event_mass B ht ht' ha (sector_borel d b) (fun u => sector_period d u b),Noise.rescale]
  have hg : 0 < gaussian T d := exp_pos _
  have hw : 0 < √(2*π*T) := by positivity
  field_simp
  ring


def massScale (T d : ℝ) := T*√(2*π*T)/gaussian T d

theorem massScale_pos {T : ℝ} (ht : 0 < T) (d : ℝ) : 0 < massScale T d := by
  unfold massScale gaussian
  positivity

omit [IsProbabilityMeasure μ] in
theorem scaled_law {T : ℝ} (ht : 0 < T) (d : ℝ) (S : Set Pose) :
    (law B T d).real S =
    (massScale T d * (paired B T d).real S)/(massScale T d * (paired B T d).real univ) := by
  rw [mul_div_mul_left _ _ (massScale_pos ht d).ne',measureReal_def,law,
    Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_inv,
    measureReal_def,measureReal_def,div_eq_inv_mul]

omit [IsProbabilityMeasure μ] in
theorem normalized {T d : ℝ}
    (hz : massScale T d * (paired B T d).real univ ≠ 0) : IsProbabilityMeasure (law B T d) := by
  have hn := (mul_ne_zero_iff.mp hz).2
  have he := ENNReal.toReal_ne_zero.mp hn
  constructor
  rw [law,Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel he.1 he.2]

end Sew

end Lift
end Vision
end BridgeSpectrum

