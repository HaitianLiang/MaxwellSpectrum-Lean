import UnwrapLeg
import SpatialLaw

/-! One-step distribution in periodic coordinates with conditional planar Gaussian noise. -/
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

def mixed (t a : ℝ) (f : Pose → ℝ≥0∞) (x : ℝ) (ω : Ω) :=
  ∫⁻ q : Point, plane B (2*t) a (x-a) q ω * f (pose q x)

omit [IsProbabilityMeasure μ] in
theorem mixed_meas {Z : Type*} [MeasurableSpace Z] {x : Z → ℝ} {ω : Z → Ω}
    (t a : ℝ) {f : Pose → ℝ≥0∞} (hf : Measurable f) (hx : Measurable x) (hw : Measurable ω) :
    Measurable (fun z => mixed B t a f (x z) (ω z)) := by
  have hm : Measurable (fun z : Z × Point =>
      plane B (2*t) a (x z.1-a) z.2 (ω z.1) * f (pose z.2 (x z.1))) :=
    (plane_measurable B _ _ ((hx.comp measurable_fst).sub_const _) measurable_snd
      (hw.comp measurable_fst)).mul (hf.comp (by unfold pose; fun_prop))
  exact hm.lintegral_prod_right'

theorem tested_eq (t a : ℝ) {f : Pose → ℝ≥0∞} (hf : Measurable f) (x : ℝ) :
    tested B (2*t) a f x = kernel1 (2*t) (x-a) * ∫⁻ ω, mixed B t a f x ω ∂μ := by
  have hh : Measurable (fun z : Point × Ω =>
      plane B (2*t) a (x-a) z.1 z.2 * f (pose z.1 x)) :=
    (plane_measurable B _ _ measurable_const measurable_fst measurable_snd).mul
      (hf.comp (by unfold pose; fun_prop))
  have hk : kernel1 (2*t) (x-a) ≠ ⊤ := ENNReal.ofReal_ne_top
  unfold tested single averaged mixed
  simp_rw [mul_assoc]
  rw [lintegral_const_mul' _ _ hk]
  congr 1
  refine Eq.trans ?_ (lintegral_lintegral_swap hh.aemeasurable)
  apply lintegral_congr
  intro q
  exact (lintegral_mul_const _ (plane_measurable B (2*t) a
    (measurable_const (a := x-a)) (measurable_const (a := q)) measurable_id)).symm

def theta (t a : ℝ) (w : ℝ → ℝ) (u : ℝ) := a + √t*w u

omit [IsProbabilityMeasure μ] in
theorem mixed_planar (t a : ℝ) {f : Pose → ℝ≥0∞} (hf : Measurable f) (z : ℝ × Ω) :
    mixed B t a f (a+√t*z.1) z.2 =
    ∫⁻ q, f (pose q (theta t a (restore B z) 1))
      ∂planar (2*t) (covariance (theta t a (restore B z))) := by
  have h : theta t a (restore B z) = angle (2*t/2) a (a+√t*z.1-a) (B.path z.2) := by
    funext u
    rw [show 2*t/2=t by ring,theta,restore,angle]; ring
  have he : theta t a (restore B z) 1 = a+√t*z.1 := by rw [theta,restore_end]
  rw [planar_test _ _ (by apply hf.comp; unfold pose; fun_prop),he,h]
  rfl

theorem endpoint_integral {t : ℝ} (ht : 0 < t) (a : ℝ)
    {f : Pose → ℝ≥0∞} (hf : Measurable f) (hp : ∀ z, f (translate z) = f z) :
    (∫⁻ z, transition B t (target a) z * f z ∂base) =
    ∫⁻ y, ∫⁻ q, f (pose q (theta t a (restore B y) 1))
      ∂planar (2*t) (covariance (theta t a (restore B y))) ∂stdLaw.prod μ := by
  have he := unwrap B (2*t) a hf hp
  rw [show 2*t/2=t by ring] at he
  rw [he]
  have hm : Measurable (fun z : ℝ × Ω => mixed B t a f z.1 z.2) :=
    mixed_meas B _ _ hf measurable_fst measurable_snd
  have hn : Measurable (fun z : ℝ × Ω => mixed B t a f (a+√t*z.1) z.2) :=
    mixed_meas B _ _ hf (by fun_prop) measurable_snd
  simp_rw [tested_eq B t a hf,← mixed_planar B t a hf]
  rw [std_integral ht a (g := fun x => ∫⁻ ω, mixed B t a f x ω ∂μ) hm.lintegral_prod_right',
    lintegral_prod _ hn.aemeasurable]

end Sew

end Lift
end Vision
end BridgeSpectrum

