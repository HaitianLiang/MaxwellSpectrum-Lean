import UnitPlane
import ChartOrder

/-! Normalisation, strict positivity and periodicity of a single explicit lifted mixture. -/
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

theorem angular_unit {T : ℝ} (ht : 0 < T) (a : ℝ) :
    (∫⁻ x : ℝ, kernel1 T (x-a)) = 1 := by
  rw [lintegral_sub_right_eq_self (kernel1 T)]
  have he (x : ℝ) : -(x^2)/T = -(1/T)*(x+0)^2 := by ring
  unfold kernel1
  simp_rw [he,ENNReal.ofReal_mul (by positivity : 0 ≤ (√(π*T))⁻¹)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,shift_integral (by positivity),
    ← ENNReal.ofReal_mul (by positivity),show π/(1/T)=π*T by rw [one_div,div_inv_eq_mul],inv_mul_cancel₀ (by positivity),ENNReal.ofReal_one]

theorem series_meas {X : Type*} [MeasurableSpace X] (T a : ℝ)
    {x : X → ℝ} {q : X → Point} (hx : Measurable x) (hq : Measurable q) :
    Measurable (fun z => series B T a (x z) (q z)) :=
  Measurable.ennreal_tsum (fun n => single_measurable B T a
    (show Measurable (fun z => winding (x z-a) n) by unfold winding; fun_prop) hq)

theorem series_pos {T : ℝ} (ht : 0 < T) (a x : ℝ) (q : Point) :
    0 < series B T a x q :=
  lt_of_lt_of_le (single_pos B ht a (winding (x-a) 0) q) (ENNReal.le_tsum (f :=
    fun n => single B T a (winding (x-a) n) q) 0)

omit [IsProbabilityMeasure μ] in
theorem series_period (T a x : ℝ) (q : Point) :
    series B T a (x+π) q = series B T a x q := by
  unfold series
  rw [← (Equiv.addRight (1 : ℤ)).tsum_eq (fun n => single B T a (winding (x-a) n) q)]
  apply tsum_congr
  intro n
  have h : winding (x+π-a) n = winding (x-a) (n+1) := by
    unfold winding; push_cast; ring
  rw [h]
  rfl

theorem slice {T : ℝ} (ht : 0 < T) (a x : ℝ) :
    (∫⁻ q : Point, series B T a x q) = ∑' n : ℤ, kernel1 T (winding (x-a) n) := by
  have h (n : ℤ) : Measurable (single B T a (winding (x-a) n)) :=
    single_measurable B T a measurable_const measurable_id
  unfold series
  rw [lintegral_tsum (fun n => (h n).aemeasurable)]
  exact tsum_congr fun n => single_unit B ht a _

def transition (t : ℝ) (p z : Pose) :=
  series B (2*t) p.2.2 z.2.2 (z.1-p.1,z.2.1-p.2.1)

theorem transition_meas (t : ℝ) (p : Pose) : Measurable (transition B t p) :=
  series_meas B _ _ (measurable_snd.comp measurable_snd)
    (show Measurable (fun z : Pose => (z.1-p.1,z.2.1-p.2.1)) by fun_prop)

theorem transition_unit {t : ℝ} (ht : 0 < t) (p : Pose) :
    (∫⁻ z, transition B t p z ∂base) = 1 := by
  rw [change_chart (transition_meas B t p)]
  have hh (x : ℝ) : (∫⁻ q : Point, transition B t p (pose q x)) =
      ∑' n : ℤ, kernel1 (2*t) (x+n*π-p.2.2) := by
    change (∫⁻ q : Point, series B (2*t) p.2.2 x (q-(p.1,p.2.1))) = _
    rw [lintegral_sub_right_eq_self (series B _ _ _),slice B (by positivity)]
    apply tsum_congr
    intro n
    rw [winding,show x-p.2.2+n*π=x+n*π-p.2.2 by ring]
  simp_rw [hh]
  have hm (n : ℤ) : Measurable (fun x : ℝ => kernel1 (2*t) (x+n*π-p.2.2)) :=
    (kernel1_measurable _).comp (by fun_prop)
  rw [lintegral_tsum (fun n => (hm n).aemeasurable),
    unfold_period (fun x => kernel1 (2*t) (x-p.2.2)),angular_unit (by positivity)]


theorem angular_finite {T : ℝ} (ht : 0 < T) (x : ℝ) :
    (∑' j : ℤ, kernel1 T (winding x j)) ≠ ⊤ := by
  have hs : Summable (fun j : ℤ => exp (-|(j:ℝ)|)) := by simpa using weighted_sum 0
  let C := (x^2+T^2)/T
  have hb (j : ℤ) : -(winding x j)^2/T ≤ C + -|(j:ℝ)| := by
    unfold C winding
    rw [div_le_iff₀ ht,add_mul,div_mul_cancel₀ _ ht.ne']
    have h : 1 ≤ π^2 := by nlinarith [Real.pi_gt_three]
    have h' := mul_le_mul_of_nonneg_left h (sq_nonneg (j:ℝ))
    nlinarith only [h',sq_nonneg (2*x+j*π),sq_abs (j:ℝ),
      sq_nonneg (2*T-|(j:ℝ)|),sq_nonneg (j:ℝ)]
  have hsum : Summable (fun j : ℤ => (√(π*T))⁻¹ * exp (-(winding x j)^2/T)) := by
    apply Summable.of_nonneg_of_le (fun _ => by positivity) _ ((hs.mul_left (exp C)).mul_left (√(π*T))⁻¹)
    intro j
    exact mul_le_mul_of_nonneg_left ((exp_le_exp.mpr (hb j)).trans (exp_add _ _).le) (by positivity)
  unfold kernel1
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum]
  exact ENNReal.ofReal_ne_top

end Sew

end Lift
end Vision
end BridgeSpectrum

