import TimeJet

/-! Uniform fourth moments on positive time intervals, independent of spatial position. -/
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

theorem major_antitone {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (m : ℕ) :
    majorTotal t m ≤ majorTotal s m := by
  have ht := hs.trans_le hst
  have hc : contrast s ≤ contrast t := by
    unfold contrast
    have he := exp_le_exp.mpr (show -t/4 ≤ -s/4 by linarith)
    linarith
  have hb (k : ℕ) : boundD t (m+1) k ≤ boundD s (m+1) k := by
    exact pow_le_pow_left₀ (inv_pos.mpr (threshold_pos ht _)).le
      ((inv_le_inv₀ (threshold_pos ht k) (threshold_pos hs k)).mpr
        (div_le_div_of_nonneg_right hc (by positivity))) _
  have hr : rhoD t ≤ rhoD s := by unfold rhoD; linarith
  have hi : inverseBound t (m+1) ≤ inverseBound s (m+1) :=
    add_le_add (hb 0) ((seq_sum ht (m+1)).tsum_le_tsum (fun k =>
      mul_le_mul (hb _) (pow_le_pow_left₀ (rho_range ht).1.le hr _)
        (pow_nonneg (rho_range ht).1.le _) (bound_pos hs _ _).le) (seq_sum hs _))
  have hp : patchBound t m ≤ patchBound s m := by
    have := cost_nn
    unfold patchBound; gcongr
  have h : Integrable (tail m) Measure.count := integrable_count_iff.mpr (tail_sum m).norm
  exact integral_mono (h.mul_const _) (h.mul_const _) (fun n => mul_le_mul_of_nonneg_left hp (tail_nn m n))

theorem major_nn {s : ℝ} (hs : 0 < s) (m : ℕ) : 0 ≤ majorTotal s m := by
  have hi : 0 ≤ inverseBound s (m+1) :=
    add_nonneg (bound_pos hs _ _).le (tsum_nonneg fun _ => (seq_pos hs _ _).le)
  have := cost_nn
  exact integral_nonneg fun n => mul_nonneg (tail_nn _ _) (by unfold patchBound; positivity)

theorem cost_bounded {s b : ℝ} (hs : 0 < s) (a C : ℝ) (m : ℕ) :
    ∃ K : ℝ, ∀ t ∈ Icc s b, ‖ratioCost t a C m‖ ≤ K := by
  apply isCompact_Icc.exists_bound_of_continuousOn
  intro t ht
  have ht' := hs.trans_le ht.1
  apply ContinuousAt.continuousWithinAt
  have hp := base_pos ht'
  have hf : ContinuousAt baseFactor t := by
    unfold baseFactor
    fun_prop (disch := positivity)
  unfold ratioCost spaceCost planeCost angleCost
  fun_prop (disch := positivity)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (B : PinnedGaussian μ)

theorem slab_gain (hB : BridgeLaw B) {s : ℝ} (hs : 0 < s) (b a : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Icc s b, ∀ z : Pose, |z.2.2| ≤ π →
      profile B t a z * gain (profile B t a) z ^ 4 ≤ L := by
  obtain ⟨C,hC,m,h'⟩ := common_jet hs a
  obtain ⟨K,hK⟩ := cost_bounded (b := b) hs a C m
  have hn := major_nn hs (m*4)
  refine ⟨2*(|K| *majorTotal s (m*4)),by positivity,?_⟩
  intro t ht' z hz
  have ht := hs.trans_le ht'.1
  have h := h' t ht'.1
  have hu : ratioCost t a C m ≤ |K| :=
    (le_abs_self _).trans ((hK t ht').trans (le_abs_self _))
  refine le_trans (b := 2*(ratioCost t a C m * majorTotal t (m*4))) ?_
    (mul_le_mul_of_nonneg_left (mul_le_mul hu (major_antitone hs ht'.1 _) (major_nn ht _) (abs_nonneg _))
      (by norm_num))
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
