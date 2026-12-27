import ShortWind

/-! Exactly two surviving lift pairs on the critical angular layer. -/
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

open Pair.Rotating
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (B : PinnedGaussian μ)
    {t d : ℝ}

def remnant (v : ℝ) (j : ℤ) := (if j = 0 then prK/2 else 0) +
  (if j = -1 then exp (-π*(2*v))*(prK/2) else 0)

theorem remnant_sum (v : ℝ) :
    (∑' j, remnant v j) = prK/2 + exp (-π*(2*v))*(prK/2) := by
  have h (k : ℤ) (x : ℝ) : Summable (fun j : ℤ => if j = k then x else 0) :=
    summable_of_ne_finset_zero (s := {k}) (by intro i hi; exact if_neg (by simpa using hi))
  unfold remnant
  rw [Summable.tsum_add (h _ _) (h _ _),tsum_ite_eq,tsum_ite_eq]

theorem outer_major (ht : 0 < t) (hu : t ≤ 1) {v r R : ℝ}
    (hd : |π/2-t*v-π/2| ≤ 1/16) (hr : |r| ≤ 1/2) (hR : 0 ≤ R)
    (hv : -π*(2*v)+1 ≤ R) (a b : ℝ) (j : ℤ) :
    ‖windOuter B t a (π/2-t*v) b r j‖ ≤ (∑' k, decay k)*2*B.noise.envelope R j := by
  have hw := inner_le B ht hu hd hr a b j
  have he : π/2-t*v = π/2-(t/2)*(2*v) := by ring
  have hm : cost (t/2) (π/2-t*v) j ≤ R + -|(j:ℝ)| := by
    rw [he] at hd ⊢
    exact cost_major (half_pos ht) (by linarith) hd hR hv j
  rw [windOuter,norm_mul,Real.norm_of_nonneg (exp_pos _).le]
  refine (mul_le_mul (exp_le_exp.mpr hm) hw (norm_nonneg _) (exp_pos _).le).trans_eq ?_
  unfold Noise.envelope; ring

theorem outer_sum (ht : 0 < t) (hu : t ≤ 1) {v r : ℝ}
    (hd : |π/2-t*v-π/2| ≤ 1/16) (hr : |r| ≤ 1/2) (a b : ℝ) :
    Summable (windOuter B t a (π/2-t*v) b r) :=
  Summable.of_norm_bounded _ ((B.noise.sum_envelope (max 0 (-π*(2*v)+1))).mul_left _)
    (outer_major B ht hu hd hr (le_max_left _ _) (le_max_right _ _) a b)

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
  {T a D b r v : ι → ℝ} {α β ρ : ℝ}

theorem outer_limit (ht : Tendsto T l (𝓝[>] 0)) (ha : Tendsto a l (𝓝 α))
    (hv : Tendsto v l (𝓝 ρ)) (hb : Tendsto b l (𝓝 β)) (hr : Tendsto r l (𝓝 0))
    (hα : axis α) (hβ : axis β) (j : ℤ) :
    Tendsto (fun i => windOuter B (T i) (a i) (π/2-T i*v i) (b i) (r i) j) l
      (𝓝 (remnant ρ j)) := by
  obtain ⟨ht',h₀⟩ := tendsto_nhdsWithin_iff.mp ht
  have hu := ht'.eventually (gt_mem_nhds zero_lt_one)
  have hd := angle_limit ht hv
  by_cases hj : j = 0
  · subst j
    have hm := inner_limit B ht ha hd hb hr hα hβ 0 (Or.inl (by simp [winding]))
    simpa [windOuter,cost_zero,remnant] using hm
  by_cases hk : j = -1
  · subst j
    have hm := inner_limit B ht ha hd hb hr hα hβ (-1)
      (Or.inr (by simp [winding]; ring))
    have he : Tendsto (fun i => exp (cost (T i/2) (π/2-T i*v i) (-1))) l
        (𝓝 (exp (-π*(2*ρ)))) := by
      refine ((hv.const_mul 2).const_mul (-π)).rexp.congr' ?_
      filter_upwards [h₀] with i hi
      rw [show π/2-T i*v i = π/2-T i/2*(2*v i) by ring,cost_neg (half_pos hi)]
    simpa [windOuter,remnant] using he.mul hm
  have hhalf : Tendsto (fun i => T i/2) l (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using ht'.div_const 2,?_⟩
    exact h₀.mono fun i hi => half_pos (show 0 < T i from hi)
  have h := (cost_decay hhalf hd hj hk).mul_const ((∑' k, decay k) * (2*B.noise.ceiling j))
  rw [zero_mul] at h
  rw [show remnant ρ j = 0 by simp [remnant,hj,hk]]
  refine squeeze_zero_norm' ?_ h
  filter_upwards [h₀,hu,close_angle hd,short_near hr] with i hi hi' hdi hri
  rw [windOuter,norm_mul,Real.norm_of_nonneg (exp_pos _).le]
  exact mul_le_mul_of_nonneg_left (inner_le B hi hi'.le hdi hri _ _ j) (exp_pos _).le

theorem winds_limit (ht : Tendsto T l (𝓝[>] 0)) (ha : Tendsto a l (𝓝 α))
    (hv : Tendsto v l (𝓝 ρ)) (hb : Tendsto b l (𝓝 β)) (hr : Tendsto r l (𝓝 0))
    (hα : axis α) (hβ : axis β) :
    Tendsto (fun i => winds B (T i) (a i) (π/2-T i*v i) (b i) (r i)) l
      (𝓝 (prK/2 + exp (-π*(2*ρ))*(prK/2))) := by
  rw [← remnant_sum]
  let R := |(-π)*(2*ρ)| + 2
  have hR : 0 ≤ R := by unfold R; positivity
  have hv' : -π*(2*ρ)+1 < R := by unfold R; linarith [le_abs_self (-π*(2*ρ))]
  obtain ⟨ht',h₀⟩ := tendsto_nhdsWithin_iff.mp ht
  refine tendsto_tsum_of_dominated_convergence
    ((B.noise.sum_envelope R).mul_left ((∑' k, decay k)*2))
    (outer_limit B ht ha hv hb hr hα hβ) ?_
  filter_upwards [h₀,ht'.eventually (gt_mem_nhds zero_lt_one),close_angle (angle_limit ht hv),
    short_near hr,(((hv.const_mul 2).const_mul (-π)).add_const 1).eventually (gt_mem_nhds hv')]
    with i hi hi' hdi hri hvi
  exact outer_major B hi hi'.le hdi hri hR hvi.le _ _

end Trial
end Lift
end Vision
end BridgeSpectrum
