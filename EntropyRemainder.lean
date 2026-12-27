import SampleSlope

/-! Exact second-order relative entropy remainder, valid even when both arguments approach zero. -/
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

def remH (x b : ℝ) := x*log x - b*log b - (log b + 1)*(x-b)

theorem remH_nn {x b : ℝ} (hx : 0 < x) (hb : 0 < b) : 0 ≤ remH x b := by
  have he := log_le_sub_one_of_pos (div_pos hb hx)
  rw [log_div hb.ne' hx.ne'] at he
  have h := mul_le_mul_of_nonneg_right he hx.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ hx.ne'] at h
  unfold remH
  linarith

theorem remH_upper {x b : ℝ} (hx : 0 < x) (hb : 0 < b) : remH x b ≤ (x-b)^2/b := by
  have he := log_le_sub_one_of_pos (div_pos hx hb)
  rw [log_div hx.ne' hb.ne'] at he
  have h := mul_le_mul_of_nonneg_right he hx.le
  unfold remH
  apply le_trans (show x*log x-b*log b-(log b+1)*(x-b) ≤ (x/b-1)*x-(x-b) by linarith)
  exact le_of_eq (by field_simp; ring)

theorem remH_exact {x b : ℝ} (hx : 0 < x) (hb : 0 < b) :
    ∃ c ∈ Icc (min x b) (max x b), remH x b = (x-b)^2/(2*c) := by
  let p := fun s : ℝ => b+s*(x-b)
  have hp (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : p s ∈ Icc (min x b) (max x b) := by
    unfold p
    rcases le_total x b with h|h
    · rw [min_eq_left h,max_eq_right h]; constructor <;> nlinarith [hs.1,hs.2]
    · rw [min_eq_right h,max_eq_left h]; constructor <;> nlinarith [hs.1,hs.2]
  let f := fun s => x*log (p s) - p s
  let g := fun s : ℝ => 2*s-s^2
  have hf (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      HasDerivAt f ((x-b)^2*(1-s)/p s) s := by
    have hpos := (lt_min hx hb).trans_le (hp s hs).1
    have hd : HasDerivAt p (x-b) s := by
      simpa [p] using (((hasDerivAt_id' s).mul_const (x-b)).const_add b)
    convert ((hd.log hpos.ne').const_mul x).sub hd using 1
    field_simp
    unfold p; ring
  have hg (s : ℝ) : HasDerivAt g (2*(1-s)) s := by
    convert ((hasDerivAt_id' s).const_mul 2).sub ((hasDerivAt_id' s).pow 2) using 1
    norm_num; ring
  obtain ⟨s,hs,he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f _ zero_lt_one
    (fun s hs => (hf s hs).continuousAt.continuousWithinAt)
    (fun s hs => hf s (Ioo_subset_Icc_self hs)) g _
    (fun s _ => (hg s).continuousAt.continuousWithinAt) (fun s _ => hg s)
  have h := hp s (Ioo_subset_Icc_self hs)
  have ht := (lt_min hx hb).trans_le h.1
  refine ⟨_,h,?_⟩
  have ef : f 1-f 0 = remH x b := by
    simp only [f,p,one_mul,zero_mul,add_zero,add_sub_cancel]
    unfold remH; ring
  rw [ef,show g 1-g 0=1 by norm_num [g],one_mul] at he
  have h₁ := sub_pos.mpr hs.2
  apply mul_left_cancel₀ h₁.ne'
  field_simp at he ⊢
  linarith only [he]

theorem remH_limit {x b : ℝ → ℝ} {k d : ℝ} (hk : 0 < k)
    (hx : Tendsto x (𝓝[>] 0) (𝓝 k)) (hb : Tendsto b (𝓝[>] 0) (𝓝 k))
    (hd : Tendsto (fun h => (x h-b h)/sigma h) (𝓝[>] 0) (𝓝 d)) :
    Tendsto (fun h => remH (x h) (b h) / h) (𝓝[>] 0) (𝓝 (d^2/k)) := by
  have hm : Tendsto (fun h => min (x h) (b h)) (𝓝[>] 0) (𝓝 k) := by simpa using hx.min hb
  have hM : Tendsto (fun h => max (x h) (b h)) (𝓝[>] 0) (𝓝 k) := by simpa using hx.max hb
  have hp := ((hm.eventually (lt_mem_nhds hk)).and (self_mem_nhdsWithin (s := Ioi (0:ℝ))))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ((hd.pow 2).div hM hk.ne') ((hd.pow 2).div hm hk.ne')
  all_goals
    filter_upwards [hp] with h hh
    have h' : 0 < h := hh.2
    obtain ⟨c,hc,e⟩ := remH_exact (lt_min_iff.mp hh.1).1 (lt_min_iff.mp hh.1).2
    simp only [Pi.div_apply]
    rw [e,div_pow,sigma_sq h',div_div,div_div]
  · exact div_le_div_of_nonneg_left (sq_nonneg _) (by have := hh.1.trans_le hc.1; positivity)
      (by nlinarith [hc.2])
  · exact div_le_div_of_nonneg_left (sq_nonneg _) (by have := hh.1; positivity)
      (by nlinarith [hc.1])

end Regularity
end Sew
end Lift
end Vision
end BridgeSpectrum
