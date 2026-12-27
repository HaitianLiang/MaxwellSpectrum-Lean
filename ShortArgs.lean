import ShortShape

/-! Sequential compactness of the normalized short directions at every relevant angular scale. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
namespace Trial
open Pair
open Sew Sew.Regularity
open scoped ENNReal

variable {T r v : ℕ → ℝ} {ρ b κ σ : ℝ}

theorem breadth_ids {t : ℝ} (ht : 0 < t) (r v : ℝ) :
    √t/breadth t v = 1-|t*v/breadth t v| ∧
    t*r/breadth t v = √t/breadth t v*√t*r ∧
    t*v/breadth t v = √t*v/(1+|√t*v|) := by
  have hd := breadth_pos ht v
  have hh := sqrt_pos_of_pos ht
  refine ⟨?_,?_,?_⟩
  · rw [abs_div,abs_of_pos hd,eq_sub_iff_add_eq,← add_div]
    exact div_self hd.ne'
  · rw [div_mul_eq_mul_div,← pow_two,sq_sqrt ht.le,div_mul_eq_mul_div]
  · have he : breadth t v = √t*(1+|√t*v|) := by
      have hh' : √t*|√t*v| = |t*v| := by
        rw [abs_mul,abs_of_pos hh,← mul_assoc,← pow_two,sq_sqrt ht.le,abs_mul,abs_of_pos ht]
      rw [breadth,mul_add,mul_one,hh']
    rw [he,div_eq_div_iff (by rw [← he]; exact hd.ne') (by positivity)]
    rw [show √t*v*(√t*(1+|√t*v|)) = √t^2*v*(1+|√t*v|) by ring,sq_sqrt ht.le]

theorem compact_coordinates (hp : ∀ n, 0 < T n) (ht : Tendsto T atTop (𝓝[>] 0))
    (hr : Tendsto r atTop (𝓝 ρ)) (hv : Tendsto (fun n => T n*v n) atTop (𝓝 σ))
    (hu : Tendsto (fun n => T n*v n/breadth (T n) (v n)) atTop (𝓝 κ)) :
    Tendsto (fun n => shortArgs (T n) (r n) (v n)) atTop
      (𝓝 (compactArg |σ| κ (1-|κ|))) ∧ |σ| *κ = σ ∧ |σ| *(1-|κ|) = 0 := by
  have hs := (tendsto_nhdsWithin_iff.mp ht).1.sqrt
  rw [sqrt_zero] at hs
  have hd : Tendsto (fun n => breadth (T n) (v n)) atTop (𝓝 |σ|) := by
    simpa only [zero_add] using hs.add hv.abs
  have hw : Tendsto (fun n => √(T n)/breadth (T n) (v n)) atTop (𝓝 (1-|κ|)) :=
    (hu.abs.const_sub 1).congr (fun n => (breadth_ids (hp n) (r n) (v n)).1.symm)
  have hz : Tendsto (fun n => T n*r n/breadth (T n) (v n)) atTop (𝓝 0) := by
    have h := (hw.mul hs).mul hr
    rw [mul_zero,zero_mul] at h
    exact h.congr (fun n => (breadth_ids (hp n) (r n) (v n)).2.1.symm)
  refine ⟨hd.prodMk_nhds (hu.prodMk_nhds (hw.prodMk_nhds hz)),?_,?_⟩
  · exact tendsto_nhds_unique (hd.mul hu) (hv.congr fun n =>
      (mul_div_cancel₀ _ (breadth_pos (hp n) (v n)).ne').symm)
  · exact tendsto_nhds_unique (hd.mul hw) (hs.congr fun n =>
      (mul_div_cancel₀ _ (breadth_pos (hp n) (v n)).ne').symm)

theorem bounded_coordinates (hp : ∀ n, 0 < T n) (ht : Tendsto T atTop (𝓝[>] 0))
    (hr : Tendsto r atTop (𝓝 ρ)) (hv : Tendsto v atTop (𝓝 b)) :
    Tendsto (fun n => shortArgs (T n) (r n) (v n)) atTop (𝓝 (compactArg 0 0 1)) := by
  have h := (tendsto_nhdsWithin_iff.mp ht).1.sqrt.mul hv
  rw [sqrt_zero,zero_mul] at h
  have hu := h.div (h.abs.const_add 1) (by norm_num)
  rw [zero_div] at hu
  have he : Tendsto (fun n => T n*v n/breadth (T n) (v n)) atTop (𝓝 0) :=
    hu.congr (fun n => (breadth_ids (hp n) (r n) (v n)).2.2.symm)
  simpa only [abs_zero,sub_zero] using (compact_coordinates hp ht hr (angle_small ht hv) he).1

theorem extract_coordinates (hp : ∀ n, 0 < T n) (ht : Tendsto T atTop (𝓝[>] 0))
    (hr : Tendsto r atTop (𝓝 ρ)) (hv : ∀ n, |T n*v n| ≤ π/3) :
    ∃ σ κ : ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ |σ| ≤ π/3 ∧
      Tendsto (fun n => T (φ n)*v (φ n)) atTop (𝓝 σ) ∧
      Tendsto (fun n => shortArgs (T (φ n)) (r (φ n)) (v (φ n))) atTop
        (𝓝 (compactArg |σ| κ (1-|κ|))) ∧ |σ| *κ = σ ∧ |σ| *(1-|κ|) = 0 := by
  let z := fun n => (T n*v n, T n*v n/breadth (T n) (v n))
  have hm (n : ℕ) : z n ∈ Icc (-(π/3)) (π/3) ×ˢ Icc (-1:ℝ) 1 := by
    refine ⟨abs_le.mp (hv n),abs_le.mp ?_⟩
    change |T n*v n/breadth (T n) (v n)| ≤ 1
    rw [abs_div,abs_of_pos (breadth_pos (hp n) _),div_le_iff₀ (breadth_pos (hp n) _),one_mul]
    exact le_add_of_nonneg_left (sqrt_nonneg _)
  obtain ⟨a,ha,φ,hφ,hh⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hm
  have hf := (continuous_fst.tendsto a).comp hh
  have hg := (continuous_snd.tendsto a).comp hh
  exact ⟨a.1,a.2,φ,hφ,abs_le.mpr ha.1,hf,
    compact_coordinates (T := T ∘ φ) (v := v ∘ φ) (fun n => hp _) (ht.comp hφ.tendsto_atTop)
      (hr.comp hφ.tendsto_atTop) hf hg⟩

end Trial
end Lift
end Vision
end BridgeSpectrum
