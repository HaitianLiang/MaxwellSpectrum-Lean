import TwistFrame

/-! Measurability, cancellation and domination for the rotation correction. -/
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

open Radial

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (A : Wiener μ)
    {k : Pose → ℝ} {L h : ℝ}

theorem adjust_meas (hk : Control k L) (h : ℝ) (z : Pose) :
    Measurable (adjust A k h z) := by
  have ht : Measurable (fun w : Ω × Point => A.W w.1 1) := (terminal_meas A).comp measurable_fst
  have hs : Measurable (sineW A h) := (Real.measurable_sin.comp (measurable_const.mul ht)).div_const _
  have ha : Measurable (angleW A h) := (Real.measurable_cos.comp (measurable_const.mul ht)).mul hs
  have h₁ := (hor_meas A (2*h)).fst
  have h₂ := (hor_meas A (2*h)).snd
  have hx := draw_meas A (2*h) z
  have hc (a b : Pose) : Measurable (fun w => crossS k a b (draw A (2*h) z w)) :=
    (hk.cross_diff a b).continuous.measurable.comp hx
  have hi (a b : Pose) : Measurable (crossInc A k h z a b) :=
    ((hc a b).sub_const _).div_const _
  have hf : Measurable (fun w => frameLoss k z (draw A (2*h) z w)) :=
    (hc (Y z) (Y z)).sub (hc _ _)
  have hj := hk.S_cont.measurable.comp (hx.prodMk
    ((show Measurable J by unfold J; fun_prop).comp (speed_meas A (2*h) z.2.2)))
  simp only [Function.comp_def] at hj
  exact ((measurable_const.mul (((ha.mul (hi _ _)).sub (h₁.mul (hi _ _))).add
    (h₂.mul (hi _ _)))).add ((hs.pow_const 2).mul hf)).sub (hj.pow_const 2)

def adjustCap (L : ℝ) (w : Ω × Point) := 39 * coef L^4 * envelope A w^2

theorem adjust_bound (hk : Control k L) (hh : 0 < h) (z : Pose) :
    ∀ᵐ w ∂sampleLaw μ, ‖adjust A k h z w‖ ≤ adjustCap A L w := by
  obtain ⟨hx,hv,hy⟩ := unit_frame z
  filter_upwards [hor_bound A hh,speed_le A (mul_pos two_pos hh) z.2.2,
    cross_inc_le A hk hh z hx hy,cross_inc_le A hk hh z hv hy,
    cross_inc_le A hk hh z hv hx] with w hw hs h₁ h₂ h₃
  obtain ⟨hsin,hcos⟩ := sine_bound A hh w
  let y := draw A (2*h) z w
  let v := J (speed A (2*h) z.2.2 w)
  let U := coef L^4*envelope A w^2
  have hp := zero_le_one.trans (env_one A w)
  have H (a b : ℝ) (ha : |a| ≤ envelope A w) (hb : |b| ≤ 6*coef L^4*envelope A w) :
      |a*b| ≤ 6*U := by
    rw [abs_mul]
    exact (mul_le_mul ha hb (abs_nonneg _) hp).trans_eq (by unfold U; ring)
  have hd : |frameLoss k z y| ≤ 2*coef L^4 := by
    rw [frameLoss,two_mul]
    exact (abs_sub _ _).trans (add_le_add (hk.cross_le hy hy y) (hk.cross_le hx hx y))
  have hf : |sineW A h w ^ 2 * frameLoss k z y| ≤ 2*U := by
    rw [abs_mul,abs_pow]
    exact (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hsin 2) hd (abs_nonneg _) (sq_nonneg _)).trans_eq
      (by unfold U; ring)
  have hj : |S k y v^2| ≤ U := by
    rw [abs_pow]
    have he := (hk.S_bound y v).trans (mul_le_mul_of_nonneg_left ((J_le _).trans hs) (sq_nonneg _))
    exact (pow_le_pow_left₀ (abs_nonneg _) he 2).trans_eq (by unfold U; ring)
  have h₄ := (abs_sub _ _).trans (add_le_add (H _ _ hcos h₁) (H _ _ hw.1 h₂))
  have h₅ := (abs_add_le _ _).trans (add_le_add h₄ (H _ _ hw.2 h₃))
  rw [adjust,norm_eq_abs]
  refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add (b := 2*(6*U+6*U+6*U)) ?_ hf)) hj).trans_eq ?_)
  · rw [abs_mul,abs_of_pos (two_pos : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_left h₅ two_pos.le
  · unfold U adjustCap; ring

variable [IsProbabilityMeasure μ]

theorem lead_zero (hh : 0 < h) (z : Pose) (k : Pose → ℝ) :
    Integrable (lead A k h z) (sampleLaw μ) ∧ (∫ w, lead A k h z w ∂sampleLaw μ) = 0 := by
  have hi : Integrable (envelope A) (sampleLaw μ) := by simpa using envelope_moment A 1
  have h₁ := (hor_meas A (2*h)).fst
  have h₂ := (hor_meas A (2*h)).snd
  have ha : Integrable (fun w => (hor A (2*h) w).1) (sampleLaw μ) :=
    hi.mono' h₁.aestronglyMeasurable ((hor_bound A hh).mono fun _ h => h.1)
  have hb : Integrable (fun w => (hor A (2*h) w).2) (sampleLaw μ) :=
    hi.mono' h₂.aestronglyMeasurable ((hor_bound A hh).mono fun _ h => h.2)
  have hea := planar_odd (μ := μ) h₁ (by intros; simp [hor,tri])
  have heb := planar_odd (μ := μ) h₂ (by intros; simp [hor,tri]; ring)
  obtain ⟨hc,hec⟩ := angle_mean A hh
  have hd : Integrable (fun w => angleW A h w * crossS k (direction 0 z) (Y z) z -
      (hor A (2*h) w).1 * crossS k (direction 1 z) (Y z) z) (sampleLaw μ) :=
    (hc.mul_const _).sub (ha.mul_const _)
  refine ⟨hd.add (hb.mul_const _),?_⟩
  unfold lead
  rw [integral_add hd (hb.mul_const _),integral_sub (hc.mul_const _) (ha.mul_const _),
    integral_mul_const,integral_mul_const,integral_mul_const,hea,heb,hec]
  ring

end Regularity
end Sew
end Lift
end Vision
end BridgeSpectrum
