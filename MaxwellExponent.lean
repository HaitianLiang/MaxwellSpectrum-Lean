import MaxwellWindow

/-! The exact logarithmic rate, uniformly on compact sets of scaled endpoint displacements. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
open Pair.Rotating

namespace Sew
open scoped ENNReal

open Pair

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Wiener μ) {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot]
    {T r : ι → ℝ} {ρ : ℝ}

theorem wiener_log_gap (ht : Tendsto T l (𝓝[>] 0)) (hr : Tendsto r l (𝓝 ρ)) :
    Tendsto (fun i => T i * Real.log (smoothGap (criticalLaw A (T i) (r i)))) l (𝓝 (-(π^2/8))) := by
  obtain ⟨h₁,h₂⟩ := wiener_smooth_gap A ht hr
  have hd : 0 < π^2-4 := by nlinarith [pi_gt_three]
  have he : 0 < 3*π^2-4 := by nlinarith
  have hc : 0 < 16*√(2*(π^2-4)/(π*(3*π^2-4))) * Real.cosh (π*ρ/2) :=
    mul_pos (by positivity) (cosh_pos _)
  have hu : Tendsto (fun i => Real.log (T i)*T i) l (𝓝 0) := by
    simpa only [Real.rpow_one,Function.comp_def] using
      (tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one).comp ht
  have hh := (((tendsto_nhdsWithin_iff.mp ht).1.mul (h₁.log hc.ne')).sub
    (hu.const_mul (3/2))).sub_const (π^2/8)
  rw [zero_mul,mul_zero,sub_zero,zero_sub] at hh
  refine hh.congr' ?_
  filter_upwards [h₂,(tendsto_nhdsWithin_iff.mp ht).2] with i hi hp
  have hp' : 0 < T i := hp
  rw [Real.log_mul (by positivity) hi.2.1.ne',Real.log_mul (by positivity) (exp_pos _).ne',
    Real.log_rpow hp',Real.log_exp]
  field_simp
  ring

theorem uniform_exponent {S : Set ℝ} (hs : IsCompact S) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ a ∈ S,
      |t*Real.log (smoothGap (criticalLaw A t a)) + π^2/8| < ε := by
  apply Trial.uniform_closed hs
  intro a
  let m := (𝓝[>] (0:ℝ)) ×ˢ 𝓝 a
  have ht : Tendsto Prod.fst m (𝓝[>] (0:ℝ)) := tendsto_fst
  have hr : Tendsto Prod.snd m (𝓝 a) := tendsto_snd
  have h := ((wiener_log_gap A ht hr).add_const (π^2/8)).abs
  rw [neg_add_cancel,abs_zero] at h
  exact h.eventually (gt_mem_nhds he)

end Sew
end Lift
end Vision
end BridgeSpectrum
