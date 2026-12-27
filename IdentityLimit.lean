import RegularLimit
import TimeReduction

/-! Conditional sharp gap given parabolic identities and the sharp gate estimates. -/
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
    (A : Wiener μ) {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]

theorem gap_from_identities [l.NeBot]
    {T r ε : ι → ℝ} {ρ s : ℝ}
    (j : ∀ t, 0 < t → t ≤ 1 → ∀ d z, Regularity.TimeIdentities (pinned A) t d z)
    (hs : 0 < s) (hs' : s < π^2/8)
    (ht : Tendsto T l (𝓝[>] 0)) (hr : Tendsto r l (𝓝 ρ)) (he : Tendsto ε l (𝓝 0))
    (G : ∀ᶠ i in l, ∀ p : Parameters (explicitKernel (pinned A) (Regularity.twice_wiener A)), p.T = T i → p.tilt = r i →
      Nonempty (GateWork rfl (smooth_explicit (pinned A) (Regularity.twice_wiener A)) p (ε i) s)) :
    let B := pinned A
    let d := fun i => π/2-T i*r i
    EndpointModel A ∧
    Tendsto (fun i => massScale (T i) (d i) * (transition B (T i) origin (target (d i))).toReal)
      l (𝓝 ((1+exp (-π*ρ))*Pair.prW)) ∧
    Tendsto (fun i => (law B (T i) (d i)).real (sectorPlus (d i)))
      l (𝓝 (1/(1+exp (-π*ρ)))) ∧
    Tendsto (fun i => (law B (T i) (d i)).real (sectorPlus (d i))ᶜ)
      l (𝓝 (exp (-π*ρ)/(1+exp (-π*ρ)))) ∧
    ∃ p : ι → Parameters (explicitKernel B (Regularity.twice_wiener A)),
    (∀ᶠ i in l, (p i).T = T i ∧ (p i).tilt = r i ∧ (p i).law = law B (T i) (d i)) ∧
    let F := fun i => frame rfl (smooth_explicit B (Regularity.twice_wiener A)) (p i)
    let gapT := fun i => gap (F i).evaluation (F i).derivative
    Tendsto (fun i => T i ^ ((3:ℝ)/2) * exp (π^2/(8*T i)) * gapT i)
      l (𝓝 (16*√(2*(π^2-4)/(π*(3*π^2-4))) * Real.cosh (π*ρ/2))) ∧
    ∀ᶠ i in l, 0 < gapT i ∧
      IsLeast (quotients (F i).evaluation (F i).derivative) (gapT i) ∧
      (∀ f, gapT i * integratedVariance ((F i).evaluation f) ≤ horizontal (F i).derivative f) ∧
      gapT i = lowValue (F i).evaluation 1 :=
  regular_gap A (Regularity.score_of_identities (pinned A) (pinned_law A) j)
    (Real.sqrt_nonneg _) hs hs' ht hr he G

end Sew
end Lift
end Vision
end BridgeSpectrum
