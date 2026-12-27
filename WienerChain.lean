import RoadBudget

/-! Two fixed well averages on the open unit cylinder. Arbitrarily small exponential loss. -/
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

open Radial
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Wiener μ) {ι : Type*} {l : Filter ι} {T r : ι → ℝ} {s ρ : ℝ}

theorem wiener_chain (hs : 0 < s)
    (ht : Tendsto T l (𝓝[>] 0)) (hr : Tendsto r l (𝓝 ρ)) :
    ∃ U V : Anchor, ∀ᶠ i in l, ∀ p : Parameters (visionKernel A),
    p.T = T i → p.tilt = r i → ∀ f : smooth,
      squareOn outsideᶜ ((frame rfl (smooth_explicit (pinned A) (twice_wiener A)) p).eval f -
        coarse p.law (sector_measurable p.angle) (U.mean f) (V.mean f)) ≤
      exp (s/p.T)/4 * dirichlet p f := by
  have he : 0 < s/4 := by positivity
  have ha : (0:ℝ) = 0 ∨ (0:ℝ) = π := Or.inl rfl
  have hb : π = 0 ∨ π = π := Or.inr rfl
  obtain ⟨U,hU⟩ := anchor_well he ha
  obtain ⟨V,hV⟩ := anchor_well he hb
  obtain ⟨D,α,C,hd,hα,hC,hD,h₁⟩ := sector_cover A he ha
  obtain ⟨B,β,F,hb',hβ,hF,hB,h₂⟩ := sector_cover A he hb
  let R := |ρ|+1
  have hg := road_budget ht hs R (3*C+3*F) (by positivity)
  have hh := ((angle_limit ht hr).sub_const (π/2)).abs.eventually
    (gt_mem_nhds (by rw [sub_self,abs_zero]; exact lt_min hα hβ : |π/2-π/2| < min α β))
  refine ⟨U,V,?_⟩
  filter_upwards [hg,hh,(tendsto_nhdsWithin_iff.mp ht).1.eventually (gt_mem_nhds zero_lt_one),
    hr.abs.eventually (gt_mem_nhds (lt_add_one |ρ|))] with i hi hj hu hv
  intro p hp hq f
  have ht' : p.T ≤ 1 := hp.trans_le hu.le
  have hr' : |p.tilt| ≤ R := by rw [hq]; exact hv.le
  have hd' : |p.angle-π/2| ≤ min α β := by rw [Parameters.angle,hp,hq]; exact hj.le
  have k : SmoothKernel (visionKernel A) := smooth_explicit _ _
  rw [hU,hV,← cost_square p f _ _ rfl k]
  refine (cover_cost p k f _ _ hd hb' hα hβ hD hB hd').trans ?_
  have hg' : (3*C+3*F)*roadCost R (s/4) p.T ≤ exp (s/p.T)/4 := by rw [hp]; exact hi
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hg' (energy_pos_weak p f))
  linarith only [h₁ p ht' hr' f,h₂ p ht' hr' f]

theorem chain_data (hs : 0 < s) (ht : Tendsto T l (𝓝[>] 0)) (hr : Tendsto r l (𝓝 ρ)) :
    ∀ᶠ i in l, ∀ p : Parameters (visionKernel A), p.T = T i → p.tilt = r i →
      Nonempty (ChainData rfl (smooth_explicit (pinned A) (twice_wiener A)) p s) := by
  obtain ⟨U,V,h⟩ := wiener_chain A hs ht hr
  exact h.mono fun _ hi p hp hq => ⟨U,V,hi p hp hq⟩

end Trial
end Lift
end Vision
end BridgeSpectrum
