import RootCritical

/-! Strict interlacing for a diagonal matrix minus the all-ones matrix at simple poles. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

def secular (a : Coord n) (r : ℝ) := ∑ k, (a k-r)⁻¹

variable {a : Coord n} {i j : Fin n}
theorem regular_tail (ha : Function.Injective a) (i : Fin n) :
    ContinuousAt (fun r : ℝ => ∑ k ∈ univ.erase i, (a k-r)⁻¹) (a i) := by
  apply tendsto_finset_sum
  intro k hk
  exact (tendsto_const_nhds.sub tendsto_id).inv₀
    (sub_ne_zero.mpr (ha.ne (mem_erase.mp hk).1))

theorem secular_right (ha : Function.Injective a) (i : Fin n) :
    Tendsto (secular a) (𝓝[>] (a i)) atBot := by
  have ht : Tendsto (fun r => r-a i) (𝓝[>] (a i)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,by filter_upwards [self_mem_nhdsWithin] with r hr; exact mem_Ioi.mpr (sub_pos.mpr hr)⟩
    simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto (fun r => r) (𝓝[>] (a i)) (𝓝 (a i))).sub_const (a i))
  have he := tendsto_neg_atTop_atBot.comp (tendsto_inv_nhdsGT_zero.comp ht)
  refine (he.atBot_add (regular_tail ha i).continuousWithinAt.tendsto).congr fun r => ?_
  rw [secular,← add_sum_erase _ _ (mem_univ i)]
  simp only [Function.comp_apply,← inv_neg,neg_sub]

theorem secular_left (ha : Function.Injective a) (i : Fin n) :
    Tendsto (secular a) (𝓝[<] (a i)) atTop := by
  have ht : Tendsto (fun r => a i-r) (𝓝[<] (a i)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,by filter_upwards [self_mem_nhdsWithin] with r hr; exact mem_Ioi.mpr (sub_pos.mpr hr)⟩
    simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto (fun r => r) (𝓝[<] (a i)) (𝓝 (a i))).const_sub (a i))
  have he := tendsto_inv_nhdsGT_zero.comp ht
  refine (he.atTop_add (regular_tail ha i).continuousWithinAt.tendsto).congr fun r => ?_
  exact add_sum_erase _ (fun k => (a k-r)⁻¹) (mem_univ i)

theorem interlace (ha : Function.Injective a) (hij : a i < a j)
    (hadj : ∀ k, a k ≤ a i ∨ a j ≤ a k) :
    ∃! r, r ∈ Ioo (a i) (a j) ∧ secular a r = 1 := by
  have hm : StrictMonoOn (secular a) (Ioo (a i) (a j)) := by
    intro x hx y hy h
    refine sum_lt_sum_of_nonempty ⟨i,mem_univ _⟩ fun k _ => ?_
    have hn : 0 < (a k-x)*(a k-y) := by
      rcases hadj k with h1|h1
      · exact mul_pos_of_neg_of_neg (sub_neg.mpr (h1.trans_lt hx.1)) (sub_neg.mpr (h1.trans_lt hy.1))
      exact mul_pos (sub_pos.mpr (hx.2.trans_le h1)) (sub_pos.mpr (hy.2.trans_le h1))
    refine lt_of_mul_lt_mul_left ?_ hn.le
    obtain ⟨h1,h2⟩ := mul_ne_zero_iff.mp hn.ne'
    field_simp
    linarith
  have hc : ContinuousOn (secular a) (Ioo (a i) (a j)) := by
    refine continuousOn_finset_sum _ fun k _ =>
      (continuousOn_const.sub continuousOn_id).inv₀ ?_
    intro x hx
    rcases hadj k with h|h
    · exact sub_ne_zero.mpr (h.trans_lt hx.1).ne
    exact sub_ne_zero.mpr (hx.2.trans_le h).ne'
  have h1 : ∀ᶠ x in 𝓝[>] (a i), x ∈ Ioo (a i) (a j) ∧ secular a x < 1 := by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds hij),
      (secular_right ha i).eventually (eventually_lt_atBot 1)] with x hx hy he
    exact ⟨⟨hx,hy⟩,he⟩
  obtain ⟨x,hx,hx'⟩ := h1.exists
  have h2 : ∀ᶠ y in 𝓝[<] (a j), y ∈ Ioo x (a j) ∧ 1 < secular a y := by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (lt_mem_nhds hx.2),
      (secular_left ha j).eventually (eventually_gt_atTop 1)] with y hy hx he
    exact ⟨⟨hx,hy⟩,he⟩
  obtain ⟨y,hy,hy'⟩ := h2.exists
  have hs : Icc x y ⊆ Ioo (a i) (a j) := fun _ h => ⟨hx.1.trans_le h.1,h.2.trans_lt hy.2⟩
  obtain ⟨r,hr,hr'⟩ := intermediate_value_Ioo hy.1.le (hc.mono hs)
    (show 1 ∈ Ioo (secular a x) (secular a y) from ⟨hx',hy'⟩)
  have hr'' := hs (Ioo_subset_Icc_self hr)
  exact ⟨r,⟨hr'',hr'⟩,fun u hu => hm.injOn hu.1 hr'' (hu.2.trans hr'.symm)⟩

end Roots
end MaxwellNetwork
