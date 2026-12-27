import TreeWiener
import MaxwellExponent

/-! Canonical midpoint and compact-window spectral limits. No Wiener process or probability space is assumed. -/
noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal
namespace BridgeSpectrum
namespace Vision
namespace Lift
namespace Sew
namespace WienerTree

open Pair

theorem canonical_maxwell :
    Tendsto (fun t : ℝ => t ^ ((3:ℝ)/2) * exp (π^2/(8*t)) *
      smoothGap (law (pinned standard) t (π/2))) (𝓝[>] 0)
      (𝓝 (16*√(2*(π^2-4)/(π*(3*π^2-4))))) ∧
    ∀ᶠ t : ℝ in 𝓝[>] 0, IsProbabilityMeasure (law (pinned standard) t (π/2)) ∧
      0 < smoothGap (law (pinned standard) t (π/2)) ∧
      IsGreatest (smoothRates (law (pinned standard) t (π/2))) (smoothGap (law (pinned standard) t (π/2))) := by
  exact maxwell_point standard

theorem canonical_window {S : Set ℝ} (hs : IsCompact S) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ a ∈ S,
      |t ^ ((3:ℝ)/2) * exp (π^2/(8*t)) * smoothGap (criticalLaw standard t a) -
        16*√(2*(π^2-4)/(π*(3*π^2-4))) * Real.cosh (π*a/2)| < ε ∧
      IsProbabilityMeasure (criticalLaw standard t a) ∧ 0 < smoothGap (criticalLaw standard t a) ∧
      IsGreatest (smoothRates (criticalLaw standard t a)) (smoothGap (criticalLaw standard t a)) := by
  exact uniform_window standard hs he

theorem canonical_exponent {S : Set ℝ} (hs : IsCompact S) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ a ∈ S,
      |t*Real.log (smoothGap (criticalLaw standard t a)) + π^2/8| < ε := by
  exact uniform_exponent standard hs he

theorem canonical_gap {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot]
    {T r : ι → ℝ} {ρ : ℝ}
    (ht : Tendsto T l (𝓝[>] 0)) (hr : Tendsto r l (𝓝 ρ)) :
    let B := pinned standard
    let d := fun i => π/2-T i*r i
    EndpointModel standard ∧
    Tendsto (fun i => massScale (T i) (d i) * (transition B (T i) origin (target (d i))).toReal)
      l (𝓝 ((1+exp (-π*ρ))*Pair.prW)) ∧
    Tendsto (fun i => (law B (T i) (d i)).real (sectorPlus (d i)))
      l (𝓝 (1/(1+exp (-π*ρ)))) ∧
    Tendsto (fun i => (law B (T i) (d i)).real (sectorPlus (d i))ᶜ)
      l (𝓝 (exp (-π*ρ)/(1+exp (-π*ρ)))) ∧
    ∃ p : ι → Parameters (explicitKernel B (Regularity.twice_wiener standard)),
    (∀ᶠ i in l, (p i).T = T i ∧ (p i).tilt = r i ∧ (p i).law = law B (T i) (d i)) ∧
    let F := fun i => frame rfl (smooth_explicit B (Regularity.twice_wiener standard)) (p i)
    let gapT := fun i => gap (F i).evaluation (F i).derivative
    Tendsto (fun i => T i ^ ((3:ℝ)/2) * exp (π^2/(8*T i)) * gapT i)
      l (𝓝 (16*√(2*(π^2-4)/(π*(3*π^2-4))) * Real.cosh (π*ρ/2))) ∧
    ∀ᶠ i in l, 0 < gapT i ∧
      IsLeast (quotients (F i).evaluation (F i).derivative) (gapT i) ∧
      (∀ f, gapT i * integratedVariance ((F i).evaluation f) ≤ horizontal (F i).derivative f) ∧
      gapT i = lowValue (F i).evaluation 1 := by
  exact wiener_sharp_gap standard ht hr

end WienerTree
end Sew
end Lift
end Vision
end BridgeSpectrum
