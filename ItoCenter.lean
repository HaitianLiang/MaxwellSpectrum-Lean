import ItoTaylor

/-! Exact centering and the Hessian contraction for the two independent tangent noises. -/
noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal
namespace BridgeSpectrum
namespace Vision
namespace Lift
namespace Sew
namespace SpatialIto

open Pair.Rotating Regularity
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  (A : Wiener μ)

theorem centered {t : ℝ} (ht : 0 < t) (z : Pose) (D : Pose →L[ℝ] ℝ) :
    Integrable (fun w => D (speed A t z.2.2 w)) (sampleLaw μ) ∧
    (∫ w, D (speed A t z.2.2 w) ∂sampleLaw μ) = 0 := by
  have hm (s) : Measurable (fun w => D (speed A s z.2.2 w)) :=
    D.continuous.measurable.comp (speed_meas A s z.2.2)
  have he : Integrable (envelope A) (sampleLaw μ) := by simpa using envelope_moment A 1
  have hi : Integrable (fun w => D (speed A t z.2.2 w)) (sampleLaw μ) := by
    refine (he.const_mul ‖D‖).mono' (hm t).aestronglyMeasurable ?_
    filter_upwards [speed_le A ht z.2.2] with w hw
    exact (D.le_opNorm _).trans (mul_le_mul_of_nonneg_left hw (norm_nonneg _))
  have hh := planar_odd (μ := μ) (f := fun w =>
    D (speed A t z.2.2 w) - D (speed A 0 z.2.2 w)) ((hm t).sub (hm 0)) (by
      intro ω w
      dsimp only
      rw [← map_sub,← map_sub,← map_neg]
      congr 1
      ext <;> simp [speed,pose,spin,hor,tri] <;> ring)
  obtain ⟨h₁,h₂,_⟩ := tangent_moments A z D
  rw [integral_sub hi h₁,h₂,sub_zero] at hh
  exact ⟨hi,hh⟩

def generator (f : Pose → ℝ) (z : Pose) :=
  (Hess f z (direction 0 z) (direction 0 z) +
    Hess f z (direction 1 z) (direction 1 z)) / 2

theorem tangent_trace (f : Pose → ℝ) (z : Pose) :
    (∫ w, Hess f z (speed A 0 z.2.2 w) (speed A 0 z.2.2 w) / 2 ∂sampleLaw μ) =
      generator f z := by
  let X := Hess f z (direction 0 z)
  let V := Hess f z (direction 1 z)
  have h (w : Ω × Point) :
      Hess f z (speed A 0 z.2.2 w) (speed A 0 z.2.2 w) =
        w.2.1*tangent A z X w + A.W w.1 1*tangent A z V w := by
    unfold X V tangent
    conv => lhs; arg 1; rw [speed_zero]
    rw [map_add,map_smul,map_smul,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,smul_eq_mul]
  simp_rw [h]
  rw [integral_div,integral_add (X_mixed A z X).1 (V_mixed A z V).1,
    (X_mixed A z X).2,(V_mixed A z V).2]
  rfl

end SpatialIto
end Sew
end Lift
end Vision
end BridgeSpectrum
