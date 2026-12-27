import SineDet
import GaussianTurn

/-! Uniform separation from singularity on a rescaled angular interval. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
open Pair.Rotating

namespace Sew
open scoped ENNReal

def box : Set Point := (Icc (0:ℝ) (1/4)) ×ˢ (Icc (1/2:ℝ) (3/4))
theorem box_meas : MeasurableSet box := measurableSet_Icc.prod measurableSet_Icc
theorem box_mass : squareLaw.real box = 1/16 := by
  have h₁ : Icc (0:ℝ) (1/4) ⊆ unitTime := Icc_subset_Icc le_rfl (by norm_num)
  have h₂ : Icc (1/2:ℝ) (3/4) ⊆ unitTime := Icc_subset_Icc (by norm_num) (by norm_num)
  rw [measureReal_def,box,squareLaw,Measure.prod_prod,
    Measure.restrict_apply measurableSet_Icc,Measure.restrict_apply measurableSet_Icc,
    inter_eq_left.mpr h₁,inter_eq_left.mpr h₂,ENNReal.toReal_mul]
  change (volume : Measure ℝ).real (Icc 0 (1/4)) * (volume : Measure ℝ).real (Icc (1/2) (3/4)) = _
  norm_num [Real.volume_real_Icc]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (B : PinnedGaussian μ)

def osc (τ a l y : ℝ) (ω : Ω) :=
  turn (fun s => y * angle τ a l (B.path ω) s)

theorem osc_cont (τ a l y : ℝ) (ω : Ω) : Continuous (osc B τ a l y ω) :=
  turn_cont (continuous_const.mul (leg_continuous B _ _ _ _))

theorem osc_meas (τ a l y : ℝ) : Measurable (Function.uncurry (osc B τ a l y)) := by
  have hv : Measurable (fun z : Ω × Point => B.path z.1 z.2.2) :=
    B.joint.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hu : Measurable (fun z : Ω × Point => B.path z.1 z.2.1) :=
    B.joint.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  unfold Function.uncurry osc turn angle
  fun_prop

def meanTurn (τ a l y : ℝ) (ω : Ω) := ∫ x, osc B τ a l y ω x ∂squareLaw

theorem mean_le (τ a l y : ℝ) (ω : Ω) : meanTurn B τ a l y ω ≤ 1 := by
  have hi : Integrable (osc B τ a l y ω) squareLaw :=
    turn_int (continuous_const.mul (leg_continuous B _ _ _ _))
  have h := integral_mono hi (integrable_const (1:ℝ)) (fun x => sin_sq_le_one _)
  simpa [meanTurn] using h

theorem mean_det (τ a l : ℝ) (k : ℕ) (ω : Ω) :
    meanTurn B τ a l (2^k) ω ≤ 4^k * (2*(matrix τ a l (B.path ω)).det) := by
  have hc := leg_continuous B τ a l ω
  rw [matrix,← turn_formula hc,← integral_const_mul]
  refine integral_mono (turn_int (continuous_const.mul hc)) ((turn_int hc).const_mul _) ?_
  intro x
  let φ := angle τ a l (B.path ω)
  change sin (2^k*φ x.2-2^k*φ x.1)^2 ≤ 4^k*sin (φ x.2-φ x.1)^2
  rw [← mul_sub]
  exact sin_dyadic k (φ x.2-φ x.1)

variable [IsProbabilityMeasure μ]

theorem osc_int (τ a l y : ℝ) :
    Integrable (Function.uncurry (osc B τ a l y)) (μ.prod squareLaw) := by
  apply (integrable_const (1:ℝ)).mono' (osc_meas B τ a l y).aestronglyMeasurable
  exact Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs,Function.uncurry,osc,turn,abs_of_nonneg (sq_nonneg _)]
    exact sin_sq_le_one _

theorem mean_lower (hB : BridgeLaw B) {τ t : ℝ} (hs : 0 < τ) (a l y : ℝ) (hy : t ≤ τ*y^2) :
    contrast t/16 ≤ ∫ ω, meanTurn B τ a l y ω ∂μ := by
  have hi := osc_int B τ a l y
  unfold meanTurn
  rw [integral_integral_swap hi]
  let g := box.indicator (fun _ => contrast t)
  have he : (∫ x, g x ∂squareLaw) = contrast t/16 := by
    rw [integral_indicator box_meas,setIntegral_const,box_mass,smul_eq_mul]
    ring
  rw [← he]
  apply integral_mono ((integrable_const _).indicator box_meas) hi.integral_prod_right
  intro x
  by_cases hx : x ∈ box
  · rw [indicator_of_mem hx]
    have h := turn_lower B hB hx.1 hx.2 hs a l y hy
    simp only [osc,turn,mul_sub] at *
    exact h
  · rw [indicator_of_not_mem hx]
    exact integral_nonneg fun _ => sq_nonneg _

end Sew

end Lift
end Vision
end BridgeSpectrum

