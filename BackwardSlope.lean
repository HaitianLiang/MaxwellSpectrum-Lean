import LocalEntropy

/-! Recover a two-sided derivative from backward increments with a continuous limit. -/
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

theorem reflected_slope {F : ℝ → ℝ} {x d : ℝ}
    (hd : Tendsto (fun h => (F x-F (x-h))/h) (𝓝[>] 0) (𝓝 d)) :
    HasDerivWithinAt (fun s => -F (-s)) d (Ici (-x)) (-x) := by
  rw [hasDerivWithinAt_iff_tendsto_slope,Ici_diff_left]
  have h : Tendsto (fun s => s-(-x)) (𝓝[>] (-x)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,(show ∀ᶠ s in 𝓝[>] (-x), -x < s from self_mem_nhdsWithin).mono
      fun _ hs => sub_pos.mpr hs⟩
    simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (a := -x) (s := Ioi (-x)))).sub_const (-x)
  refine (hd.comp h).congr' (Eventually.of_forall fun s => ?_)
  simp only [Function.comp_apply,slope_def_field,neg_neg,show x-(s- -x) = -s by ring]
  ring

theorem backward_derivative {S : Set ℝ} (hS : IsOpen S) {F G : ℝ → ℝ} (hc : ContinuousOn F S)
    (hg : ContinuousOn G S)
    (hd : ∀ x ∈ S, Tendsto (fun h => (F x-F (x-h))/h) (𝓝[>] 0) (𝓝 (G x)))
    {x : ℝ} (hx : x ∈ S) : HasDerivAt F (G x) x := by
  rw [hasDerivAt_iff_tendsto_slope,Metric.tendsto_nhds]
  intro ε hε
  have h := (hg.continuousAt (hS.mem_nhds hx)).eventually (ball_mem_nhds _ (half_pos hε))
  obtain ⟨r,hr,hh⟩ := Metric.mem_nhds_iff.mp (inter_mem (hS.mem_nhds hx) h)
  let U := fun t => -F (-t) - G x*t
  have local_bound (a b : ℝ) (ha : a ∈ ball x r) (hb : b ∈ ball x r) (hab : a ≤ b) :
      ‖U (-a)-U (-b)‖ ≤ ε/2*((-a)-(-b)) := by
    have he (t : ℝ) (ht : t ∈ Icc (-b) (-a)) : -t ∈ ball x r := by
      apply (convex_ball x r).ordConnected.uIcc_subset ha hb
      rw [uIcc_of_le hab]; exact ⟨by linarith [ht.2],by linarith [ht.1]⟩
    have hu : ContinuousOn U (Icc (-b) (-a)) :=
      ((hc.comp continuous_neg.continuousOn (fun t ht => (hh (he t ht)).1)).neg).sub
        (continuousOn_const.mul continuousOn_id)
    apply norm_image_sub_le_of_norm_deriv_right_le_segment (f' := fun t => G (-t) - G x) hu _ _
      _ (right_mem_Icc.mpr (neg_le_neg hab))
    · intro t ht
      have h₁ := reflected_slope (hd (-t) (hh (he t (Ico_subset_Icc_self ht))).1)
      rw [neg_neg] at h₁
      have h₂ : HasDerivAt (fun s => G x*s) (G x) t := by simpa using (hasDerivAt_id' t).const_mul (G x)
      exact h₁.sub h₂.hasDerivWithinAt
    · intro t ht
      rw [← dist_eq_norm]
      exact (mem_ball.mp (hh (he t (Ico_subset_Icc_self ht))).2).le
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr)] with y hne hy
  have hxy : y ≠ x := hne
  have he : |F y-F x-G x*(y-x)| ≤ ε/2*|y-x| := by
    rcases le_total y x with h'|h'
    · have hb := local_bound _ _ hy (mem_ball_self hr) h'
      rw [abs_of_nonpos (sub_nonpos.mpr h')]
      rw [← abs_neg,show -(F y-F x-G x*(y-x))=U (-y)-U (-x) by simp [U]; ring,
        show -(y-x)= -y - -x by ring]
      exact hb
    · have hb := local_bound _ _ (mem_ball_self hr) hy h'
      rw [abs_of_nonneg (sub_nonneg.mpr h')]
      rw [show F y-F x-G x*(y-x)=U (-x)-U (-y) by simp [U]; ring,
        show y-x= -x - -y by ring]
      exact hb
  rw [Real.dist_eq,slope_def_field,div_sub' (sub_ne_zero.mpr hxy),abs_div,mul_comm (y-x)]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  rw [div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hxy))]
  exact he

end Regularity
end Sew
end Lift
end Vision
end BridgeSpectrum
