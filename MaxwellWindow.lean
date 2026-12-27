import WienerSmooth

/-! Uniform critical asymptotics and positivity on compact sets of tilts, including the exact Maxwell point. -/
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

theorem uniform_window {S : Set ℝ} (hs : IsCompact S) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ a ∈ S,
      |t ^ ((3:ℝ)/2) * exp (π^2/(8*t)) * smoothGap (criticalLaw A t a) -
        16*√(2*(π^2-4)/(π*(3*π^2-4))) * Real.cosh (π*a/2)| < ε ∧
      IsProbabilityMeasure (criticalLaw A t a) ∧ 0 < smoothGap (criticalLaw A t a) ∧
      IsGreatest (smoothRates (criticalLaw A t a)) (smoothGap (criticalLaw A t a)) := by
  apply Trial.uniform_closed hs
  intro a
  let m := (𝓝[>] (0:ℝ)) ×ˢ 𝓝 a
  have ht : Tendsto Prod.fst m (𝓝[>] (0:ℝ)) := tendsto_fst
  have hr : Tendsto Prod.snd m (𝓝 a) := tendsto_snd
  obtain ⟨h₁,h₂⟩ := wiener_smooth_gap A ht hr
  have hc : Continuous (fun x : ℝ =>
      16*√(2*(π^2-4)/(π*(3*π^2-4))) * Real.cosh (π*x/2)) := by fun_prop
  have hd := (h₁.sub ((hc.tendsto a).comp hr)).abs
  simp only [sub_self,abs_zero] at hd
  exact (hd.eventually (gt_mem_nhds he)).and h₂

theorem maxwell_point :
    Tendsto (fun t : ℝ => t ^ ((3:ℝ)/2) * exp (π^2/(8*t)) *
      smoothGap (law (pinned A) t (π/2))) (𝓝[>] 0)
      (𝓝 (16*√(2*(π^2-4)/(π*(3*π^2-4))))) ∧
    ∀ᶠ t : ℝ in 𝓝[>] 0, IsProbabilityMeasure (law (pinned A) t (π/2)) ∧
      0 < smoothGap (law (pinned A) t (π/2)) ∧
      IsGreatest (smoothRates (law (pinned A) t (π/2))) (smoothGap (law (pinned A) t (π/2))) := by
  simpa only [criticalLaw,mul_zero,sub_zero,zero_div,cosh_zero,mul_one,id_eq] using
    (wiener_smooth_gap A (T := fun t : ℝ => t) (l := 𝓝[>] 0) (r := fun _ => 0) (ρ := 0)
      tendsto_id tendsto_const_nhds)

end Sew
end Lift
end Vision
end BridgeSpectrum
