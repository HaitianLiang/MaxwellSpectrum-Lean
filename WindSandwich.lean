import WindSum

/-! The actual midpoint angular marginal is squeezed between translates of a single tilted Gaussian, up to polynomial loss. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


def windCloud (t : ℝ) (i : Fin n) (f : Torus n → ℝ≥0∞) :=
  ∫⁻ x, radial t x * f (project (x+halfRay i)) ∂angleLaw n t

def windPeak (n : ℕ) (T : ℝ) := ENNReal.ofReal (exp (-actionMin n/T))

def windMass (hn : 3 ≤ n) (T : ℝ) := massFactor hn T (ray (originIndex hn))

def windObservable (hn : 3 ≤ n) (T : ℝ) (f : Torus n → ℝ≥0∞) :=
  ∫⁻ x, f x.val.1 ∂maxwellMeasure hn T

theorem wind_ray {T : ℝ} (ht : 0 < T) (i : Fin n)
    {f : Torus n → ℝ≥0∞} (hf : Measurable f) :
    windIntegral (T/2) (ray i) f = windPeak n T * windCloud (T/2) i f := by
  unfold windIntegral
  rw [completed_square (half_pos ht) (ray_sum i) (f := fun y => f (project y)) (hf.comp project_meas),
    mul_div_cancel₀ T (by norm_num : (2:ℝ) ≠ 0),radial,ray_length,
    show -(1-1/(n:ℝ))/(2*T) = -actionMin n/T by unfold actionMin; ring]
  rfl

theorem wind_lower (hn : 3 ≤ n) {T : ℝ} (ht : 0 < T) (j : Fin n)
    {f : Torus n → ℝ≥0∞} (hf : Measurable f) :
    prefloor n (T/2) * windPeak n T * windCloud (T/2) j f ≤
      windMass hn T * windObservable hn T f := by
  let i := originIndex hn
  let k := windShift j i
  have hm : Measurable (fun x => radial (T/2) (ray j - x) * f (project x)) :=
    ((radial_meas _).comp (measurable_const.sub measurable_id)).mul (hf.comp project_meas)
  rw [mul_assoc,← wind_ray ht j hf,windIntegral,← lintegral_const_mul _ hm,
    windMass,windObservable,maxwellMeasure,angular_formula hn ht _ hf]
  refine lintegral_mono fun y => ?_
  rw [← mul_assoc]
  refine mul_le_mul_right' (le_trans ?_ (ENNReal.le_tsum (f := sliceTerm hn (T/2) (ray i) y) k)) _
  have he : leg y (ray i) k = ray j-y := by rw [leg,← add_sub_assoc,windShift_eq]
  rw [sliceTerm,he,mul_comm]
  exact mul_le_mul_left' (slice_lower hn (half_pos ht) _ _) _

theorem wind_upper (hn : 3 ≤ n) {T : ℝ} (ht : 0 < T) (hs : T/2 ≤ 1)
    (hv : speed n (T/2) ≤ 1) {f : Torus n → ℝ≥0∞} (hf : Measurable f) :
    ENNReal.ofReal (T/2)^n * (windMass hn T * windObservable hn T f) ≤
    lossConst n * windFactor n * (prefloor n (T/2) * windPeak n T) *
      ∑ j, windCloud (T/2) j f := by
  let i := originIndex hn
  let t := T/2
  let b := ray i
  let F (k : Shift n) (y : Coord n) := radial t (b+shift k-y) * f (project y)
  have hm (k) : Measurable (F k) :=
    ((radial_meas _).comp (measurable_const.sub measurable_id)).mul (hf.comp project_meas)
  let c := prefloor n t * lossConst n
  have he : Measurable (fun y => angularSum hn t b y * f (project y)) :=
    (angular_meas hn t b).mul (hf.comp project_meas)
  rw [windMass,windObservable,maxwellMeasure,angular_formula hn ht _ hf,← lintegral_const_mul _ he]
  calc
    _ ≤ ∫⁻ y, c * ∑' k, F k y ∂angleLaw n t := by
      refine lintegral_mono fun y => ?_
      simp only [angularSum,← ENNReal.tsum_mul_right,← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun k => ?_
      have hh := mul_le_mul_right' (slice_upper hn (half_pos ht) hv y (leg y b k))
        (radial t (leg y b k) * f (project y))
      unfold sliceTerm F c prefloor
      rw [show b+shift k-y = leg y b k by rw [leg,add_sub_assoc]]
      exact le_trans (le_of_eq (by unfold b i t; ac_rfl)) hh
    _ = c * ∑' k, windIntegral t (b + shift k) f := by
      rw [lintegral_const_mul _ (Measurable.ennreal_tsum hm),lintegral_tsum (fun k => (hm k).aemeasurable)]
      rfl
    _ ≤ c * (windFactor n * ∑ j, windIntegral t (ray j) f) :=
      mul_le_mul_left' (wind_sum (half_pos ht) hs i hf) _
    _ = _ := by
      unfold t c
      simp_rw [wind_ray ht _ hf,← mul_sum]
      unfold t
      ac_rfl

end Roots
end MaxwellNetwork
