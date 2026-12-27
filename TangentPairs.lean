import CrossScore

/-! Polarization on the Gaussian tangent space and orthogonality of the two leading noises. -/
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
    [IsProbabilityMeasure μ]

def tangent (z : Pose) (D : Pose →L[ℝ] ℝ) (w : Ω × Point) := D (speed A 0 z.2.2 w)

theorem tangent_pair (z : Pose) (D G : Pose →L[ℝ] ℝ) :
    Integrable (fun w => tangent A z D w*tangent A z G w) (sampleLaw μ) ∧
    (∫ w, tangent A z D w*tangent A z G w ∂sampleLaw μ) =
      D (direction 0 z)*G (direction 0 z) + D (direction 1 z)*G (direction 1 z) := by
  let F := fun D => fun w => tangent A z D w ^ 2
  have hf (D) : Integrable (F D) (sampleLaw μ) := (tangent_moments A z D).2.2.1
  have he (D) : (∫ w, F D w ∂sampleLaw μ) =
      D (direction 0 z)^2+D (direction 1 z)^2 := (tangent_moments A z D).2.2.2
  have e : (fun w => tangent A z D w*tangent A z G w) =
      fun w => (F (D+G) w-F D w-F G w)/2 := by
    funext w; simp only [F,tangent,ContinuousLinearMap.add_apply]; ring
  have h : Integrable (fun w => F (D+G) w - F D w) (sampleLaw μ) := (hf _).sub (hf _)
  rw [e]
  refine ⟨(h.sub (hf G)).div_const _,?_⟩
  rw [integral_div,integral_sub h (hf G),integral_sub (hf _) (hf _),he,he,he,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply]
  ring

def Xdual (z : Pose) : Pose →L[ℝ] ℝ := cos z.2.2 • xL + sin z.2.2 • yL

theorem Xdual_spec (z : Pose) :
    Xdual z (direction 0 z) = 1 ∧ Xdual z (direction 1 z) = 0 := by
  change cos z.2.2*cos z.2.2+sin z.2.2*sin z.2.2 = 1 ∧ cos z.2.2*0+sin z.2.2*0 = 0
  constructor
  · nlinarith [sin_sq_add_cos_sq z.2.2]
  · ring

omit [IsProbabilityMeasure μ] in
theorem tangent_X (z : Pose) : tangent A z (Xdual z) = fun w => w.2.1 := by
  funext w
  rw [tangent,speed_zero,map_add,map_smul,map_smul,(Xdual_spec z).1,(Xdual_spec z).2]
  simp

omit [IsProbabilityMeasure μ] in
theorem tangent_V (z : Pose) : tangent A z θL = fun w => A.W w.1 1 := rfl

theorem X_mixed (z : Pose) (D : Pose →L[ℝ] ℝ) :
    Integrable (fun w => w.2.1*tangent A z D w) (sampleLaw μ) ∧
    (∫ w, w.2.1*tangent A z D w ∂sampleLaw μ) = D (direction 0 z) := by
  simpa only [tangent_X, (Xdual_spec z).1,(Xdual_spec z).2,one_mul,zero_mul,add_zero]
    using tangent_pair A z (Xdual z) D

theorem V_mixed (z : Pose) (D : Pose →L[ℝ] ℝ) :
    Integrable (fun w => A.W w.1 1*tangent A z D w) (sampleLaw μ) ∧
    (∫ w, A.W w.1 1*tangent A z D w ∂sampleLaw μ) = D (direction 1 z) := by
  simpa only [tangent_V, show θL (direction 0 z)=0 from rfl,show θL (direction 1 z)=1 from rfl,
    one_mul,zero_mul,zero_add] using tangent_pair A z θL D

include A in
theorem X_moment (z : Pose) :
    Integrable (fun w => w.2.1^2) (sampleLaw μ) ∧
    (∫ w, w.2.1^2 ∂sampleLaw μ) = 1 := by
  have h := (tangent_moments A z (Xdual z)).2.2
  change Integrable (fun w => tangent A z (Xdual z) w ^ 2) (sampleLaw μ) ∧
    (∫ w, tangent A z (Xdual z) w ^ 2 ∂sampleLaw μ) = _ at h
  simpa [tangent_X,Xdual_spec] using h

theorem V_moment (z : Pose) :
    Integrable (fun w => (A.W w.1 1)^2) (sampleLaw μ) ∧
    (∫ w, (A.W w.1 1)^2 ∂sampleLaw μ) = 1 := by
  have h := (tangent_moments A z θL).2.2
  change Integrable (fun w => tangent A z θL w ^ 2) (sampleLaw μ) ∧
    (∫ w, tangent A z θL w ^ 2 ∂sampleLaw μ) = _ at h
  simpa [tangent_V, show θL (direction 0 z)=0 from rfl,show θL (direction 1 z)=1 from rfl] using h

end Regularity
end Sew
end Lift
end Vision
end BridgeSpectrum
