import RadialWeight

/-! The radial inequality by differentiating a positive Gaussian mixture along a line. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
open Pair.Rotating

namespace Radial

def dilate (x : Pose) (a : ℝ) : Pose := (a*x.1,a*x.2.1,x.2.2)

theorem dilate_one (x : Pose) : dilate x 1 = x := by simp [dilate]

theorem dilate_deriv (x : Pose) : HasDerivAt (dilate x) (ray x) 1 := by
  simpa [dilate,ray] using (((hasDerivAt_id' (1:ℝ)).mul_const x.1).prodMk
    (((hasDerivAt_id' (1:ℝ)).mul_const x.2.1).prodMk (hasDerivAt_const 1 x.2.2)))

/-- A radial slice of a positive Gaussian mixture. The coefficient c absorbs
the precision and the direction. The finite measure includes all amplitudes. -/
def Mixture (t : ℝ) (f : Pose → ℝ) : Prop :=
  ∀ x, ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧
    (∀ᵐ c ∂ν, (size x-1)/(2*t) ≤ c) ∧
    ∀ a ∈ Icc (0:ℝ) 1, f (dilate x a) = ∫ c, exp (-c*a^2) ∂ν

variable {t : ℝ} {f : Pose → ℝ}

theorem Mixture.compare (h : Mixture t f) (ht : 0 < t) (x : Pose) {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) :
    f x ≤ exp (((size x-1)/(2*t))*(a^2-1)) * f (dilate x a) := by
  obtain ⟨ν,hν,hc,he⟩ := h x
  have h₁ := he 1 ⟨zero_le_one,le_rfl⟩
  rw [dilate_one] at h₁
  have hpos : 0 ≤ (size x-1)/(2*t) := div_nonneg (sub_nonneg.mpr (size_ge _)) (by positivity)
  have hi : Integrable (fun c => exp (-c*a^2)) ν := by
    refine (integrable_const (1:ℝ)).mono' (show Continuous (fun c : ℝ => exp (-c*a^2)) by fun_prop).aestronglyMeasurable ?_
    filter_upwards [hc] with c h
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hpos.trans h)) (sq_nonneg _)
  rw [h₁,he a ha,← integral_const_mul]
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => (exp_pos _).le) (hi.const_mul _)
  filter_upwards [hc] with c h
  rw [← exp_add,exp_le_exp]
  have hv : a^2 ≤ 1 := pow_le_one₀ ha.1 ha.2
  linarith only [mul_le_mul_of_nonpos_right h (sub_nonpos.mpr hv)]

theorem left_min {F : ℝ → ℝ} {r : ℝ} (hd : HasDerivAt F r 1)
    (h : ∀ a ∈ Icc (0:ℝ) 1, F 1 ≤ F a) : r ≤ 0 := by
  have ht : Tendsto (slope F 1) (𝓝[<] 1) (𝓝 r) :=
    (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono _ (fun _ hu => ne_of_lt hu))
  refine le_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)]
    with a ha ha'
  rw [slope_def_field]
  exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (h a ⟨le_of_lt ha',le_of_lt ha⟩))
    (sub_nonpos.mpr (le_of_lt ha))

theorem Mixture.radial (h : Mixture t f) (ht : 0 < t) (hf : ContDiff ℝ 1 f) (x : Pose) :
    t*fderiv ℝ f x (ray x) ≤ -(size x-1)*f x := by
  let r := (size x-1)/(2*t)
  have he : HasDerivAt (fun a : ℝ => exp (r*(a^2-1))) (2*r) 1 := by
    convert ((((hasDerivAt_id' (1:ℝ)).pow 2).sub_const 1).const_mul r).exp using 1
    norm_num; ring
  have hd := (hf.differentiable le_rfl (dilate x 1)).hasFDerivAt.comp_hasDerivAt 1 (dilate_deriv x)
  have hb := left_min (he.mul hd) (fun a ha => by
    simpa [Function.comp,dilate_one] using (h.compare ht x ha))
  simp [dilate_one] at hb
  have hr : 2*r*t = size x-1 := by unfold r; field_simp; ring
  linarith only [mul_le_mul_of_nonneg_right hb ht.le,congrArg (fun v => v * f x) hr]

end Radial

end Lift
end Vision
end BridgeSpectrum

