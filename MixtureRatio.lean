import FourthRatio

/-! Fourth powers of the relative derivative norms, uniformly in the unbounded planar variables. -/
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

def gain (k : Pose → ℝ) (z : Pose) :=
  max ‖k z‖ (max ‖fderiv ℝ k z‖ ‖fderiv ℝ (fderiv ℝ k) z‖) / k z

theorem gain_spec {k : Pose → ℝ} {z : Pose} (hk : ContDiff ℝ 2 k) (hp : 0 < k z) :
    1 ≤ gain k z ∧ Jet k z (k z * gain k z) := by
  have he : k z ≤ max ‖k z‖ (max ‖fderiv ℝ k z‖ ‖fderiv ℝ (fderiv ℝ k) z‖) :=
    (le_abs_self _).trans (le_max_left _ _)
  unfold gain
  rw [le_div_iff₀ hp,one_mul,mul_div_cancel₀ _ hp.ne']
  exact ⟨he,hk,le_max_left _ _,(le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _)⟩

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (B : PinnedGaussian μ) {t a C : ℝ} {m : ℕ}

def ratioCost (t a C : ℝ) (m : ℕ) := ((2/baseFactor t)^3*C^4) * spaceCost t a (m*4)

theorem mixture_four (hB : BridgeLaw B) (ht : 0 < t) (hC : 0 ≤ C)
    {z : Pose} (hz : |z.2.2| ≤ π)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℤ × Ω → E}
    (hF : ∀ p, Valid t a (B.path p.2) → ‖F p‖ ≤
      C * radius t a (B.path p.2) p.1 z ^ m * kinetic t a (B.path p.2) p.1 z) :
    profile B t a z * (‖∫ p, F p ∂(Measure.count.prod μ)‖ / profile B t a z)^4 ≤
      2 * (ratioCost t a C m * majorTotal t (m*4)) := by
  have hp := positive_profile B hB ht a z
  rw [profile_integral B ht a] at hp ⊢
  have hi : Integrable (fun p => terms B t a p z) (Measure.count.prod μ) := by
    by_contra hn
    exact hp.ne' (integral_undef hn)
  have hj := (major_int B hB ht a z (m*4)).const_mul (ratioCost t a C m)
  have hd := base_pos ht
  have hr : 0 ≤ ratioCost t a C m := mul_nonneg (by positivity) (space_nn _ _ _)
  refine (ratio_four hi hj hp (F := F) ?_).trans ?_
  · intro x hx
    filter_upwards [mixed_major B hB ht a (m*4) hz] with p h
    have hv := zero_le_one.trans (radius_ge h.1 p.1 z).1
    have hs := young_four hx (mul_nonneg hC (pow_nonneg hv m))
      (kinetic_pos _ _ _ _ _).le hd (kinetic_lower ht h.1 p.1 z)
    refine (mul_le_mul_of_nonneg_left (hF p h.1) (pow_nonneg hx 3)).trans (hs.trans ?_)
    apply add_le_add le_rfl
    have hh := mul_le_mul_of_nonneg_left h.2 (show 0 ≤ (2/baseFactor t)^3*C^4 by positivity)
    rw [pow_mul] at hh
    rw [mul_pow C]
    unfold ratioCost
    convert hh using 1 <;> ring
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (major_uniform B hB ht a z _) hr) (by norm_num)

theorem gain_four (hB : BridgeLaw B) (ht : 0 < t) (a : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ z : Pose, |z.2.2| ≤ π →
      profile B t a z * gain (profile B t a) z ^ 4 ≤ L := by
  obtain ⟨C,hC,m,h⟩ := kinetic_jet t a
  let L := 2 * (ratioCost t a C m * majorTotal t (m*4))
  refine ⟨max L 0,le_max_right _ _,fun z hz => le_trans ?_ (le_max_left _ _)⟩
  have hf := profile_derivatives B hB ht a
  have hj (p : ℤ × Ω) (hv : Valid t a (B.path p.2)) := h _ hv p.1 z
  unfold gain
  rcases max_choice ‖profile B t a z‖
      (max ‖fderiv ℝ (profile B t a) z‖ ‖fderiv ℝ (fderiv ℝ (profile B t a)) z‖) with e|e
  · rw [e]
    have he := mixture_four B hB ht hC hz (a := a) (m := m)
      (F := fun p => terms B t a p z) fun p hv => (hj p hv).val
    rw [profile_integral B ht a] at he ⊢
    exact he
  · rw [e]
    rcases max_choice ‖fderiv ℝ (profile B t a) z‖ ‖fderiv ℝ (fderiv ℝ (profile B t a)) z‖ with e'|e'
    · rw [e',hf.2.1 z]
      exact mixture_four B hB ht hC hz (a := a) (m := m)
        (F := fun p => fderiv ℝ (terms B t a p) z) fun p hv => (hj p hv).fst
    · rw [e',hf.2.2 z]
      exact mixture_four B hB ht hC hz (a := a) (m := m)
        (F := fun p => fderiv ℝ (fderiv ℝ (terms B t a p)) z) fun p hv => (hj p hv).snd

end Regularity
end Sew
end Lift
end Vision
end BridgeSpectrum
