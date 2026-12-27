import CarriedLimit

/-! Exact conditional square completion, retaining the subtracted conditional mean. -/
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

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem carry_algebra {h K P U X Y r : ℝ} (hh : 0 < h) (hk : 0 < K)
    (h₁ : P = sigma h * X + r*K) (h₂ : U = sigma h^2*Y + (2*r*sigma h)*X + r^2*K) :
    (U-P^2/K)/h = 2*(Y-X^2/K) := by
  rw [h₁,h₂]
  field_simp
  linear_combination K*(K*Y-X^2)*sigma_sq hh

theorem variance_nonneg {a b : Ω → ℝ} (ha : Integrable (fun w => a w^2) μ)
    (hb : Integrable (fun w => b w^2) μ) (hc : Integrable (fun w => a w*b w) μ)
    (hp : 0 < ∫ w, a w^2 ∂μ) :
    (∫ w, a w*b w ∂μ)^2/(∫ w, a w^2 ∂μ) ≤ ∫ w, b w^2 ∂μ := by
  let r := (∫ w, a w*b w ∂μ)/(∫ w, a w^2 ∂μ)
  have hh : 0 ≤ ∫ w, b w^2 - (2*r)*(a w*b w) + r^2*a w^2 ∂μ :=
    integral_nonneg fun w => by simp only [Pi.zero_apply]; nlinarith [sq_nonneg (b w - r*a w)]
  have hm : Integrable (fun w => b w^2-2*r*(a w*b w)) μ := hb.sub (hc.const_mul _)
  rw [integral_add hm (ha.const_mul _),integral_sub hb (hc.const_mul _),
    integral_const_mul,integral_const_mul] at hh
  unfold r at hh
  apply sub_nonneg.mp
  convert hh using 1
  field_simp; ring

variable (A : Wiener μ) [IsProbabilityMeasure μ]
    {k : Pose → ℝ} {L h : ℝ}

def carryGap (k : Pose → ℝ) (h : ℝ) (z v : Pose) :=
  ((∫ w, carried A k h z v w ^ 2 ∂sampleLaw μ) - S (run (pinned A) h k) z v ^ 2)/h

def sampleRoot (k : Pose → ℝ) (h : ℝ) (z : Pose) (w : Ω × Point) := √(k (draw A (2*h) z w))

theorem sampleRoot_spec (hk : Control k L) (hh : 0 < h) (z : Pose) :
    Integrable (fun w => sampleRoot A k h z w ^ 2) (sampleLaw μ) ∧
    (∫ w, sampleRoot A k h z w ^ 2 ∂sampleLaw μ) = run (pinned A) h k z := by
  simp only [sampleRoot,sq_sqrt (hk.pos _).le]
  exact ⟨bounded_int (hk.smooth.continuous.measurable.comp (draw_meas A _ _)) (fun w => (hk.jet _).val),
    (sample_run A hh z hk.smooth.continuous.measurable (fun y => (hk.jet y).val) hk.per).symm⟩

theorem Control.S_pull (hk : Control k L) (z v : Pose) :
    √(k z)*S k z v = fderiv ℝ k z v := by
  rw [S,← mul_assoc,mul_self_sqrt (hk.pos z).le,score_formula hk.smooth (hk.pos z),
    mul_div_cancel₀ _ (hk.pos z).ne']

theorem weighted_int (hk : Control k L) (hh : 0 < h) (z v : Pose) (hv : ‖v‖ ≤ 1) :
    Integrable (weighted A k h z v) (sampleLaw μ) :=
  ((envelope_moment A 2).const_mul _).mono' (weighted_meas A hk h z v).aestronglyMeasurable
    (weighted_bound A hk hh z v hv)

theorem res_sq_int (hk : Control k L) (hh : 0 < h) (z v : Pose) (hv : ‖v‖ ≤ 1) :
    Integrable (fun w => residual A k h z v w ^ 2) (sampleLaw μ) :=
  ((envelope_moment A 4).const_mul _).mono' ((res_meas A hk h z v).pow_const 2).aestronglyMeasurable
    (res_sq_bound A hk hh z v hv)

omit [IsProbabilityMeasure μ] in
theorem carry_sum (hh : 0 < h) (k : Pose → ℝ) (z v : Pose) (w : Ω × Point) :
    carried A k h z v w = sigma h*residual A k h z v w + refScore k h z v*sampleRoot A k h z w := by
  rw [residual,mul_div_cancel₀ _ (sigma_pos hh).ne',sampleRoot,sub_add_cancel]

theorem carry_split (hk : Control k L) (hh : 0 < h) (z v : Pose) (hv : ‖v‖ ≤ 1) :
    let r := refScore k h z v
    let b := residual A k h z v
    let c := weighted A k h z v
    let U := fun w => carried A k h z v w^2
    Integrable U (sampleLaw μ) ∧
    (∫ w, U w ∂sampleLaw μ) = sigma h^2*(∫ w, b w^2 ∂sampleLaw μ) +
      (2*r*sigma h)*(∫ w, c w ∂sampleLaw μ) + r^2*run (pinned A) h k z := by
  intro r b c U
  let a := sampleRoot A k h z
  have e : U = fun w => sigma h^2*b w^2+(2*r*sigma h)*c w + r^2*a w^2 := by
    funext w
    unfold U
    rw [carry_sum A hh]
    change (sigma h*b w+r*a w)^2 = sigma h^2*b w^2+(2*r*sigma h)*(a w*b w)+r^2*a w^2
    ring
  have i : Integrable (fun w => sigma h^2*b w^2) (sampleLaw μ) :=
    (res_sq_int A hk hh z v hv).const_mul _
  have j := (weighted_int A hk hh z v hv).const_mul (2*r*sigma h)
  have l := (sampleRoot_spec A hk hh z).1.const_mul (r^2)
  have ij : Integrable (fun w => sigma h^2*b w^2+(2*r*sigma h)*c w) (sampleLaw μ) := i.add j
  rw [e]
  refine ⟨ij.add l,?_⟩
  rw [integral_add ij l,integral_add i j,integral_const_mul,integral_const_mul,integral_const_mul]
  rw [← (sampleRoot_spec A hk hh z).2]

end Regularity
end Sew
end Lift
end Vision
end BridgeSpectrum
