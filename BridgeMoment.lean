import EndpointMoment

/-! Fubini argument for a pinned continuous fluctuation. No independence or path supremum estimate. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
open Pair.Rotating

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

structure Noise (μ : Measure Ω) where
  path : Ω → ℝ → ℝ
  joint : Measurable (Function.uncurry path)
  cont : ∀ ω, Continuous (path ω)
  pin0 : ∀ ω, path ω 0 = 0
  pin1 : ∀ ω, path ω 1 = 0
  fourth : ∃ C : ℝ, ∀ u ∈ unitTime, Integrable (fun ω => (path ω u)^4) μ ∧
    (∫ ω, (path ω u)^4 ∂μ) ≤ C*(u*(1-u))^2

namespace Noise
variable (B : Noise μ)

omit [IsProbabilityMeasure μ] in
theorem joint_four : Measurable (fun z : Ω × ℝ => moment4 (B.path z.1) z.2) := by
  unfold moment4
  exact (B.joint.pow_const 4).div (by fun_prop)

theorem fourth_prod :
    Integrable (fun z : Ω × ℝ => moment4 (B.path z.1) z.2)
      (μ.prod (volume.restrict unitTime)) := by
  obtain ⟨C,hC⟩ := B.fourth
  refine (integrable_prod_iff' B.joint_four.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    exact (hC u hu).1.div_const _
  · refine (integrable_const |C|).mono' ?_ ?_
    · exact B.joint_four.stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    simp only [Real.norm_eq_abs,abs_of_nonneg (moment4_nn _ _)]
    rw [abs_of_nonneg (integral_nonneg (fun ω => moment4_nn _ _))]
    unfold moment4
    rw [integral_div]
    by_cases h : u*(1-u)=0
    · simp [h]
    apply (div_le_iff₀ (sq_pos_of_ne_zero h)).mpr
    exact (hC u hu).2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))

theorem integrable_mass : Integrable (fun ω => mass4 (B.path ω)) μ :=
  B.fourth_prod.integral_prod_left

theorem regular_ae : ∀ᵐ ω ∂μ, IntegrableOn (moment4 (B.path ω)) unitTime :=
  B.fourth_prod.prod_right_ae

omit [IsProbabilityMeasure μ] in
theorem at_time (u : ℝ) : Measurable (fun ω => B.path ω u) :=
  B.joint.comp (measurable_id.prodMk measurable_const)

omit [IsProbabilityMeasure μ] in
theorem score_measurable (T a : ℝ) : Measurable (fun ω => score (liftPath T a (B.path ω))) := by
  have hp : Measurable (fun z : Ω × ℝ => liftPath T a (B.path z.1) z.2) :=
    (measurable_const.mul measurable_snd).add (measurable_const.mul B.joint)
  have hf (g : ℝ → ℝ) (hg : Measurable g) :
      Measurable (fun ω => ∫ u in unitTime, g (liftPath T a (B.path ω) u)) :=
    (hg.comp hp).stronglyMeasurable.integral_prod_right'.measurable
  unfold score Sym.det covariance
  exact measurable_const.div (measurable_const.mul
    (((hf (fun x => cos x^2) (by fun_prop)).mul
      (hf (fun x => sin x^2) (by fun_prop))).sub
        ((hf (fun x => sin x*cos x) (by fun_prop)).pow_const 2)).sqrt)

def major (j : ℤ) (ω : Ω) := 16384*(1+(8+32*(j:ℝ)^2)+mass4 (B.path ω))

theorem major_int (j : ℤ) : Integrable (B.major j) μ :=
  ((integrable_const _).add B.integrable_mass).const_mul _

theorem uniform_score {T d : ℝ} (ht : 0 ≤ T) (ht' : T ≤ 1) (ha : |d-π/2| ≤ 1/16)
    (j : ℤ) : ∀ᵐ ω ∂μ, score (liftPath T (winding d j) (B.path ω)) ≤ B.major j ω := by
  filter_upwards [B.regular_ae] with ω hω
  refine (score_bound (B.cont ω) (B.pin0 ω) (B.pin1 ω) hω ht ht' ha j).trans ?_
  have hd : |d| ≤ 2 := by
    rw [abs_le] at ha ⊢
    constructor <;> linarith [pi_lt_d2,pi_gt_three]
  have hj := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pi_pos.le pi_lt_four.le 2)
    (sq_nonneg (j:ℝ))
  have hd' := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs] at hd'
  unfold major winding
  linarith only [hj,hd',sq_nonneg (d-(j:ℝ)*π)]

end Noise

end Lift
end Vision
end BridgeSpectrum

