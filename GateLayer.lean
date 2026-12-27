import Disintegration

/-! Uniform loss of angular mass away from the two limiting wells. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
open Pair.Rotating

/-- A fixed neighborhood of both gates, separated from ±π/4 modulo π. -/
def strip := {x : ℝ | |sin (2*x)| ≤ 1/2}

theorem strip_closed : IsClosed strip :=
  isClosed_le (show Continuous (fun x : ℝ => |sin (2*x)|) by fun_prop) continuous_const

theorem strip_period (x : ℝ) : x+π ∈ strip ↔ x ∈ strip := by
  simp [strip,show 2*(x+π) = 2*x+2*π by ring,sin_add_two_pi]

theorem all_midpoints_out (j : ℤ) : winding (π/2) j * (1/2) ∉ strip := by
  have hz : |(-1:ℝ)^j| = 1 := by rw [← Real.norm_eq_abs,norm_zpow]; simp
  change ¬ |sin (2*(winding (π/2) j*(1/2)))| ≤ 1/2
  rw [show 2*(winding (π/2) j*(1/2)) = π/2+j*π by unfold winding; ring,
    sin_add_int_mul_pi,sin_pi_div_two,mul_one,hz]
  norm_num

variable {ι : Type*} {l : Filter ι} {T r : ι → ℝ} {ρ : ℝ}

theorem strip_avoided (ht : Tendsto T l (𝓝[>] 0)) (hr : Tendsto r l (𝓝 ρ))
    (j : ℤ) (β : ℝ → ℝ) :
    ∀ᶠ i in l, liftPath (T i) (winding (π/2-T i*r i) j) β (1/2) ∉ strip := by
  have hw := (angle_limit ht hr).add_const ((j:ℝ)*π)
  exact (path_limit (tendsto_nhdsWithin_iff.mp ht).1 hw β (1/2)).eventually
    (strip_closed.isOpen_compl.mem_nhds (all_midpoints_out j))

namespace Noise
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (B : Noise μ)
def stripTerm (T d : ℝ) (j : ℤ) := exp (cost T d j) * B.average T d j strip

theorem strip_dom (ht : Tendsto T l (𝓝[>] 0)) (hr : Tendsto r l (𝓝 ρ)) :
    ∃ R : ℝ, ∀ᶠ i in l, ∀ j,
      exp (cost (T i) (π/2-T i*r i) j) ≤ exp (R + -|(j:ℝ)|) ∧
      ‖B.stripTerm (T i) (π/2-T i*r i) j‖ ≤ B.envelope R j := by
  let R := |(-π)*ρ| + 2
  have hR : 0 ≤ R := by unfold R; positivity
  have hv : -π*ρ+1 < R := by unfold R; linarith [le_abs_self (-π*ρ)]
  refine ⟨R,?_⟩
  obtain ⟨ht',hpos⟩ := tendsto_nhdsWithin_iff.mp ht
  filter_upwards [hpos,ht'.eventually (gt_mem_nhds zero_lt_one),close_angle (angle_limit ht hr),
    ((hr.const_mul (-π)).add_const 1).eventually (gt_mem_nhds hv)] with i hi ht₁ ha hri
  intro j
  have hb := B.average_bound (le_of_lt hi) (le_of_lt ht₁) ha j strip
  have hw := Real.exp_le_exp.mpr (cost_major hi (le_of_lt ht₁) ha hR (le_of_lt hri) j)
  refine ⟨hw,?_⟩
  unfold stripTerm envelope
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (exp_pos _).le hb.1)]
  exact mul_le_mul hw hb.2 hb.1 (exp_pos _).le

variable [l.IsCountablyGenerated]

theorem strip_decay (ht : Tendsto T l (𝓝[>] 0)) (hr : Tendsto r l (𝓝 ρ)) :
    Tendsto (fun i => ∑' j, B.stripTerm (T i) (π/2-T i*r i) j) l (𝓝 0) := by
  obtain ⟨R,hR⟩ := B.strip_dom ht hr
  have h (j : ℤ) : Tendsto (fun i => B.stripTerm (T i) (π/2-T i*r i) j) l (𝓝 ((fun _ => (0:ℝ)) j)) := by
    have hv : Tendsto (fun i => B.average (T i) (π/2-T i*r i) j strip) l (𝓝 0) := by
      apply B.average_limit ht (angle_limit ht hr) j (fun _ => strip) (fun _ => strip_closed.measurableSet)
      intro ω
      apply tendsto_const_nhds.congr'
      filter_upwards [strip_avoided ht hr j (B.path ω)] with i hi
      rw [contribution,indicator_of_not_mem hi]
    have hz := hv.const_mul (exp (R + -|(j:ℝ)|))
    rw [mul_zero] at hz
    have nn (i : ι) : 0 ≤ B.average (T i) (π/2-T i*r i) j strip :=
      integral_nonneg (fun ω => (contribution_bounds _ _ _ _ _).1)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
    · exact Eventually.of_forall fun i => mul_nonneg (exp_pos _).le (nn i)
    · exact hR.mono fun i hi => mul_le_mul_of_nonneg_right (hi j).1 (nn i)
  have hz := tendsto_tsum_of_dominated_convergence (B.sum_envelope R)
    (g := fun _ => (0:ℝ)) h (hR.mono fun _ hi j => (hi j).2)
  simpa using hz

theorem strip_ratio (ht : Tendsto T l (𝓝[>] 0)) (hr : Tendsto r l (𝓝 ρ)) (b : Bool) :
    Tendsto (fun i => let d := π/2-T i*r i; B.raw (T i) d strip / B.raw (T i) d (sector d b))
      l (𝓝 0) := by
  have hp : principal ρ b ≠ 0 := by
    have := Pair.prW_pos
    cases b <;> simp [principal,this.ne']
  have h := (B.strip_decay ht hr).div (B.scaled_limit ht hr b) hp
  rw [zero_div] at h
  apply h.congr'
  filter_upwards with i
  let d := π/2-T i*r i
  have he : B.raw (T i) d strip = gaussian (T i) d * ∑' j, B.stripTerm (T i) d j := by
    rw [raw,← tsum_mul_left]
    apply tsum_congr
    intro j
    unfold stripTerm gaussian
    rw [← mul_assoc,← exp_add]; congr 2; unfold cost; ring
  change _ = B.raw (T i) d strip / B.raw (T i) d (sector d b)
  rw [he,rescale,mul_div_mul_left _ _ (show gaussian (T i) d ≠ 0 from (exp_pos _).ne')]
  rfl

end Noise

end Lift
end Vision
end BridgeSpectrum

