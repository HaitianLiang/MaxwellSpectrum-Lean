import ArcDriver

/-! Second-order inequalities for a squared quantity and two opposite perturbations. They are preserved by integration. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


structure ArcPair (x y z e : ℝ) : Prop where
  left : (y-x)^2 ≤ e*(x+y)
  right : (z-x)^2 ≤ e*(x+z)
  upper : y+z-2*x ≤ e
  lower : 2*x-(y+z) ≤ e

theorem ArcPair.mul {x y z e : ℝ} (H : ArcPair x y z e) {c : ℝ} (hc : 0 ≤ c) :
    ArcPair (c*x) (c*y) (c*z) (c*e) := by
  constructor
  · linarith only [mul_le_mul_of_nonneg_left H.left (sq_nonneg c)]
  · linarith only [mul_le_mul_of_nonneg_left H.right (sq_nonneg c)]
  · linarith only [mul_le_mul_of_nonneg_left H.upper hc]
  · linarith only [mul_le_mul_of_nonneg_left H.lower hc]

theorem arc_pair_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {x y z e : Ω → ℝ}
    (hx : Integrable x μ) (hy : Integrable y μ) (hz : Integrable z μ) (he : Integrable e μ)
    (hnn : ∀ᵐ w ∂μ, 0 ≤ x w ∧ 0 ≤ y w ∧ 0 ≤ z w ∧ 0 ≤ e w)
    (h : ∀ᵐ w ∂μ, ArcPair (x w) (y w) (z w) (e w)) :
    ArcPair (∫ w, x w ∂μ) (∫ w, y w ∂μ) (∫ w, z w ∂μ) (∫ w, e w ∂μ) := by
  have hl (f : Ω → ℝ) (hf : Integrable f μ) (hn : ∀ᵐ w ∂μ, 0 ≤ f w)
      (hp : ∀ᵐ w ∂μ, (f w-x w)^2 ≤ e w*(x w+f w)) :
      ((∫ w, f w ∂μ)-(∫ w, x w ∂μ))^2 ≤ (∫ w, e w ∂μ) * ((∫ w, x w ∂μ)+(∫ w, f w ∂μ)) := by
    let A := (∫ w, x w ∂μ) + ∫ w, f w ∂μ
    let B := (∫ w, f w ∂μ) - ∫ w, x w ∂μ
    have hx₀ := integral_nonneg_of_ae (hnn.mono fun w hw => hw.1)
    have hf₀ := integral_nonneg_of_ae hn
    by_cases ha : 0 < A
    · have hm : (∫ w, 2*B*(f w-x w) ∂μ) ≤ ∫ w, A*e w + (B^2/A)*(x w+f w) ∂μ := by
        refine integral_mono_ae ((hf.sub hx).const_mul _) ((he.const_mul _).add ((hx.add hf).const_mul _)) ?_
        filter_upwards [hnn,hn,hp] with w hw hfw hpw
        by_cases hh : 0 < x w + f w
        · apply le_of_mul_le_mul_right _ hh
          have h₁ : A * (B^2/A) = B^2 := mul_div_cancel₀ _ ha.ne'
          apply le_of_mul_le_mul_left _ ha
          rw [← mul_assoc A (_+_),mul_add A,← mul_assoc A (B^2/A),h₁]
          linarith only [sq_nonneg (A*(f w-x w) - B*(x w+f w)),
            mul_le_mul_of_nonneg_left hpw (sq_nonneg A)]
        have h₁ : f w = 0 := by linarith [hw.1]
        have h₂ : x w = 0 := by linarith [hw.1]
        simp only [h₁,h₂,sub_self,mul_zero,add_zero]
        exact mul_nonneg ha.le hw.2.2.2
      have h₁ : Integrable (fun w => B^2/A*(x w+f w)) μ := (hx.add hf).const_mul _
      rw [integral_add (he.const_mul _) h₁,integral_const_mul,integral_sub hf hx,integral_const_mul,
        integral_const_mul,integral_add hx hf] at hm
      change 2*B*B ≤ A * _ + (B^2/A)*A at hm
      rw [div_mul_cancel₀ _ ha.ne'] at hm
      change B^2 ≤ _*A
      linarith only [hm]
    have h₁ : A = 0 := le_antisymm (not_lt.mp ha) (add_nonneg hx₀ hf₀)
    have h₂ : B = 0 := by unfold A at h₁; unfold B; linarith
    change B^2 ≤ _ * A
    simp [h₁,h₂]
  have hyz : Integrable (fun w => y w+z w) μ := hy.add hz
  refine ⟨hl y hy (hnn.mono fun _ hw => hw.2.1) (h.mono fun _ hw => hw.left),
    hl z hz (hnn.mono fun _ hw => hw.2.2.1) (h.mono fun _ hw => hw.right),?_,?_⟩
  · rw [← integral_add hy hz,← integral_const_mul,← integral_sub hyz (hx.const_mul _)]
    exact integral_mono_ae (hyz.sub (hx.const_mul _)) he (h.mono fun _ hw => hw.upper)
  rw [← integral_add hy hz,← integral_const_mul,← integral_sub (hx.const_mul _) hyz]
  exact integral_mono_ae ((hx.const_mul _).sub hyz) he (h.mono fun _ hw => hw.lower)

end Roots
end MaxwellNetwork
