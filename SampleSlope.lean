import SpeedLaw

/-! Differentiability along the sampled paths and centering of the leading increment. -/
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

open Asymptotics
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (A : Wiener μ)
variable {f : Pose → ℝ} {L : ℝ}

def sigma (h : ℝ) := √(2*h)
theorem sigma_pos {h : ℝ} (hh : 0 < h) : 0 < sigma h := by unfold sigma; positivity
theorem sigma_sq {h : ℝ} (hh : 0 < h) : sigma h ^ 2 = 2*h := sq_sqrt (by positivity)
theorem sigma_limit : Tendsto sigma (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  simpa only [mul_zero,sqrt_zero,sigma] using (h.const_mul (2:ℝ)).sqrt

theorem to_zero : Tendsto (fun h : ℝ => 2*h) (𝓝[>] 0) (𝓝 0) := by
  simpa using (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0) |>
    fun hh => (tendsto_id.mono_left hh).const_mul (2:ℝ))

theorem draw_limit (z : Pose) (w : Ω × Point) :
    Tendsto (fun h => draw A (2*h) z w) (𝓝[>] 0) (𝓝 z) := by
  have he := sigma_limit.smul ((speed_cont A z.2.2 w).tendsto.comp to_zero)
  rw [zero_smul] at he
  simpa using he.const_add z

theorem inc_limit (z : Pose) (w : Ω × Point) (hf : DifferentiableAt ℝ f z) :
    Tendsto (fun h => (f (draw A (2*h) z w)-f z) / sigma h) (𝓝[>] 0)
      (𝓝 (fderiv ℝ f z (speed A 0 z.2.2 w))) := by
  let v := fun h => speed A (2*h) z.2.2 w
  let p := fun h => sigma h • v h
  have hv : Tendsto v (𝓝[>] 0) (𝓝 (speed A 0 z.2.2 w)) := (speed_cont A _ w).tendsto.comp to_zero
  have hp : Tendsto p (𝓝[>] 0) (𝓝 0) := by simpa using sigma_limit.smul hv
  have hb : p =O[𝓝[>] 0] sigma := by
    refine isBigO_iff.mpr ⟨‖speed A 0 z.2.2 w‖+1,?_⟩
    filter_upwards [hv.norm.eventually (gt_mem_nhds (lt_add_one _))] with h hh
    rw [show p h = sigma h • v h from rfl,norm_smul,mul_comm]
    exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg _)
  have hd := (((hasFDerivAt_iff_isLittleO_nhds_zero.mp hf.hasFDerivAt).comp_tendsto hp).trans_isBigO hb).tendsto_div_nhds_zero
  have ht := hd.add (((fderiv ℝ f z).continuous.tendsto _).comp hv)
  rw [zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hs := (sigma_pos hh).ne'
  change (f (z+sigma h • v h)-f z - fderiv ℝ f z (sigma h • v h))/sigma h + fderiv ℝ f z (v h) =
    (f (z+sigma h • v h)-f z)/sigma h
  rw [map_smul,smul_eq_mul]
  field_simp; ring

theorem increment_bound {z : Pose} {h : ℝ} (hh : 0 < h)
    (hf : Differentiable ℝ f) (hb : ∀ z, ‖fderiv ℝ f z‖ ≤ L) :
    ∀ᵐ w ∂sampleLaw μ, |f (draw A (2*h) z w)-f z| ≤ L*(sigma h*envelope A w) := by
  filter_upwards [speed_le A (mul_pos two_pos hh) z.2.2] with w hw
  have he := Convex.norm_image_sub_le_of_norm_fderiv_le (fun x _ => hf x) (fun x _ => hb x)
    convex_univ (mem_univ z) (mem_univ (draw A (2*h) z w))
  rw [norm_eq_abs,draw,add_sub_cancel_left,norm_smul,norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)] at he
  exact he.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw (sigma_pos hh).le)
    ((norm_nonneg _).trans (hb z)))

variable [IsProbabilityMeasure μ]

theorem mean_inc (z : Pose) {M : ℝ} (hf : Differentiable ℝ f)
    (hb : ∀ z, ‖fderiv ℝ f z‖ ≤ L) (hm : ∀ z, ‖f z‖ ≤ M) (hp : ∀ y, f (translate y) = f y) :
    Tendsto (fun h => (run (pinned A) h f z-f z)/sigma h) (𝓝[>] 0) (𝓝 0) := by
  have he := (tangent_moments A z (fderiv ℝ f z)).2.1
  let F := fun h w => (f (draw A (2*h) z w)-f z)/sigma h
  have H : Tendsto (fun h => ∫ w, F h w ∂sampleLaw μ) (𝓝[>] 0) (𝓝 0) := by
    conv_rhs => rw [← he]
    refine tendsto_integral_filter_of_dominated_convergence (fun w => L*envelope A w)
      (Eventually.of_forall fun h => (((hf.continuous.measurable.comp
        (draw_meas A (2*h) z)).sub_const _).div_const _).aestronglyMeasurable) ?_
      (by simpa using (envelope_moment A 1).const_mul L)
      (Eventually.of_forall fun w => inc_limit A z w (hf z))
    filter_upwards [self_mem_nhdsWithin] with h hh
    filter_upwards [increment_bound A (z := z) hh hf hb] with w hw
    unfold F
    rw [norm_eq_abs,abs_div,abs_of_pos (sigma_pos hh),div_le_iff₀ (sigma_pos hh)]
    exact hw.trans_eq (by ring)
  refine H.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hi : Integrable (fun w => f (draw A (2*h) z w)) (sampleLaw μ) :=
    bounded_int (hf.continuous.measurable.comp (draw_meas A _ _)) (fun w => hm _)
  unfold F
  rw [sample_run A hh z hf.continuous.measurable hm hp,integral_div,
    integral_sub hi (integrable_const _)]
  simp

end Regularity
end Sew
end Lift
end Vision
end BridgeSpectrum
