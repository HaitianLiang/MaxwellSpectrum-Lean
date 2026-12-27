import RelativeJets

/-! A fourth moment inequality for normalized derivatives of a positive mixture. -/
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

theorem young_four {x A u d f : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ A) (hu : 0 ≤ u)
    (hd : 0 < d) (hf : d*u ≤ f) :
    x^3*(A*u) ≤ x^4/2*f + ((2/d)^3 * A^4)*u := by
  have hpos := (mul_nonneg hd.le hu).trans hf
  by_cases h : A ≤ x*d/2
  · have hh := mul_le_mul_of_nonneg_right h (show 0 ≤ x^3*u by positivity)
    have he := mul_le_mul_of_nonneg_left hf (show 0 ≤ x^4/2 by positivity)
    exact le_add_of_le_of_nonneg (by linarith only [he,hh]) (by positivity)
  · have he : x ≤ (2/d)*A := by rw [div_mul_eq_mul_div,le_div_iff₀ hd]; linarith
    apply le_add_of_nonneg_of_le (by positivity)
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx he 3) (mul_nonneg ha hu)).trans ?_
    exact le_of_eq (by ring)

theorem ratio_four {X E : Type*} [MeasurableSpace X] {ν : Measure X}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f U : X → ℝ} {F : X → E}
    (hf : Integrable f ν) (hU : Integrable U ν) (hp : 0 < ∫ p, f p ∂ν)
    (h : ∀ x : ℝ, 0 ≤ x → ∀ᵐ p ∂ν, x^3*‖F p‖ ≤ x^4/2*f p + U p) :
    (∫ p, f p ∂ν) * (‖∫ p, F p ∂ν‖ / (∫ p, f p ∂ν))^4 ≤ 2 * ∫ p, U p ∂ν := by
  let x := ‖∫ p, F p ∂ν‖ / (∫ p, f p ∂ν)
  have hx : 0 ≤ x := div_nonneg (norm_nonneg _) hp.le
  have he : ‖∫ p, F p ∂ν‖ = x * ∫ p, f p ∂ν := (div_mul_cancel₀ _ hp.ne').symm
  have hb := norm_integral_le_of_norm_le (f := fun p => x^3 • F p)
    ((hf.const_mul (x^4/2)).add hU) (by
      filter_upwards [h x hx] with p h₁
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hx _)]
      exact h₁)
  rw [integral_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hx _),he,
    integral_add' (hf.const_mul _) hU,integral_const_mul] at hb
  change _ * x^4 ≤ _
  linarith only [hb]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (B : PinnedGaussian μ) {t : ℝ}

def majorTotal (t : ℝ) (m : ℕ) :=
  ∫ n : ℤ, tail m n * patchBound t m ∂Measure.count

theorem major_uniform (hB : BridgeLaw B) (ht : 0 < t) (a : ℝ) (z : Pose) (m : ℕ) :
    (∫ p, major B t a z m p ∂(Measure.count.prod μ)) ≤ majorTotal t m := by
  rw [integral_prod _ (major_int B hB ht a z m)]
  have hi : Integrable (tail m) Measure.count := integrable_count_iff.mpr (tail_sum m).norm
  refine integral_mono_of_nonneg ?_ (hi.mul_const (patchBound t m)) ?_
  · filter_upwards with n
    change 0 ≤ ∫ ω, tail m n * patchWeight B t a (inc a n z) m ω ∂μ
    exact integral_nonneg fun ω => mul_nonneg (tail_nn _ _) (weight_nn B _ _ _ _ _)
  · filter_upwards with n
    change (∫ ω, tail m n * patchWeight B t a (inc a n z) m ω ∂μ) ≤ _
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (weight_spec B hB ht a (inc a n z) m).2.1 (tail_nn _ _)

theorem mixed_major (hB : BridgeLaw B) (ht : 0 < t) (a : ℝ) (m : ℕ)
    {z : Pose} (hz : |z.2.2| ≤ π) :
    ∀ᵐ p ∂((Measure.count : Measure ℤ).prod μ), Valid t a (B.path p.2) ∧
      radius t a (B.path p.2) p.1 z ^ m * kinetic t a (B.path p.2) p.1 z ≤
        spaceCost t a m * major B t a z m p := by
  have ha := ae_all_iff.mpr (fun n => (weight_spec B hB ht a (inc a n z) m).2.2)
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ha.and (all_good B ht a))] with p hp
  have hv : Valid t a (B.path p.2) := ⟨B.cont _,hp.2⟩
  refine ⟨hv,(joint_cost ht hv hz p.1 m).trans ?_⟩
  unfold major
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left (hp.1 p.1 _ (by simp)) (mul_nonneg (space_nn _ _ _) (tail_nn _ _))

end Regularity
end Sew
end Lift
end Vision
end BridgeSpectrum
