import TwistBound

/-! The two drift terms from the rotation of the frame and differentiation of the flow. -/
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

def correction (k : Pose → ℝ) (z : Pose) :=
  2*(fderiv ℝ (crossS k (direction 0 z) (Y z)) z (direction 1 z) -
     fderiv ℝ (crossS k (direction 1 z) (Y z)) z (direction 0 z)) - S k z (direction 0 z)^2

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (A : Wiener μ)
    {k : Pose → ℝ} {L : ℝ}

def adjustZero (k : Pose → ℝ) (z : Pose) (w : Ω × Point) :=
  2*(A.W w.1 1 * tangent A z (fderiv ℝ (crossS k (direction 0 z) (Y z)) z) w -
    w.2.1 * tangent A z (fderiv ℝ (crossS k (direction 1 z) (Y z)) z) w) +
    A.W w.1 1 ^ 2 * frameLoss k z z - w.2.1^2*S k z (Y z)^2

theorem adjust_limit (hk : Control k L) (z : Pose) (w : Ω × Point) :
    Tendsto (fun h => adjust A k h z w) (𝓝[>] 0) (𝓝 (adjustZero A k z w)) := by
  have hc (a b : Pose) : Tendsto (fun h => crossInc A k h z a b w) (𝓝[>] 0)
      (𝓝 (tangent A z (fderiv ℝ (crossS k a b) z) w)) :=
    inc_limit A z w (hk.cross_diff a b z)
  have hf : Continuous (frameLoss k z) :=
    (hk.cross_diff (Y z) (Y z)).continuous.sub (hk.cross_diff _ _).continuous
  have h₁ := (continuous_fst.tendsto _).comp (hor_limit A w)
  have h₂ := (continuous_snd.tendsto _).comp (hor_limit A w)
  obtain ⟨hs,ha⟩ := sine_limit A w
  have hj := ((show Continuous J by unfold J; fun_prop).tendsto _).comp
    ((speed_cont A z.2.2 w).tendsto.comp to_zero)
  have hx := (hk.S_cont.tendsto _).comp ((draw_limit A z w).prodMk_nhds hj)
  have he : S k z (J (speed A 0 z.2.2 w)) = w.2.1*S k z (Y z) := by
    rw [J_speed,S_mix]
    simp [hor,gram_zero,tri,Sym.det]
  have hv := (((((ha.mul (hc (direction 0 z) (Y z))).sub (h₁.mul (hc (direction 1 z) (Y z)))).add
    (h₂.mul (hc (direction 1 z) (direction 0 z)))).const_mul 2).add
      ((hs.pow 2).mul ((hf.tendsto _).comp (draw_limit A z w)))).sub (hx.pow 2)
  simp only [zero_mul,add_zero,he,mul_pow] at hv
  exact hv

variable [IsProbabilityMeasure μ]

theorem adjust_integral (k : Pose → ℝ) (z : Pose) :
    (∫ w, adjustZero A k z w ∂sampleLaw μ) = correction k z := by
  let D := fderiv ℝ (crossS k (direction 0 z) (Y z)) z
  let G := fderiv ℝ (crossS k (direction 1 z) (Y z)) z
  obtain ⟨i₁,h₁⟩ := V_mixed A z D
  obtain ⟨i₂,h₂⟩ := X_mixed A z G
  obtain ⟨i₃,h₃⟩ := V_moment A z
  obtain ⟨i₄,h₄⟩ := X_moment A z
  have hi : Integrable (fun w => A.W w.1 1*tangent A z D w-w.2.1*tangent A z G w) (sampleLaw μ) :=
    i₁.sub i₂
  have hj : Integrable (fun w => 2*(A.W w.1 1*tangent A z D w-w.2.1*tangent A z G w) +
      A.W w.1 1^2*frameLoss k z z) (sampleLaw μ) := (hi.const_mul _).add (i₃.mul_const _)
  unfold adjustZero
  rw [integral_sub hj (i₄.mul_const _),integral_add (hi.const_mul _) (i₃.mul_const _),
    integral_const_mul,integral_sub i₁ i₂,integral_mul_const,integral_mul_const,h₁,h₂,h₃,h₄]
  unfold D G correction frameLoss crossS; ring

theorem adjust_int (L : ℝ) : Integrable (adjustCap A L) (sampleLaw μ) :=
  (envelope_moment A 2).const_mul _

theorem adjust_expectation (hk : Control k L) (z : Pose) :
    Tendsto (fun h => ∫ w, adjust A k h z w ∂sampleLaw μ) (𝓝[>] 0) (𝓝 (correction k z)) := by
  rw [← adjust_integral A]
  exact tendsto_integral_filter_of_dominated_convergence (adjustCap A L)
    (Eventually.of_forall fun h => (adjust_meas A hk h z).aestronglyMeasurable)
    (by filter_upwards [self_mem_nhdsWithin] with h hh using adjust_bound A hk hh z)
    (adjust_int A L) (Eventually.of_forall (adjust_limit A hk z))

end Regularity
end Sew
end Lift
end Vision
end BridgeSpectrum
