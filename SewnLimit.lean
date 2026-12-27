import ExplicitKernel
import DensitySew
import KernelLimit

/-! Reduction from explicit single-leg series to the spectral theorem for the normalized pair. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
open Pair.Rotating

namespace Sew
open scoped ENNReal

open Pair Radial
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (B : PinnedGaussian μ) [IsProbabilityMeasure μ]
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot]

def ScoreBound (B : PinnedGaussian μ) (H : ℝ) : Prop :=
  ∀ t, 0 < t → t ≤ 1 → ∀ d z i, t*|differentiate i (profile B t d) z| ≤
    H * √(size z) * profile B t d z

theorem explicit_bounds (h : Twice B) {H : ℝ} (j : ScoreBound B H) :
    LegBounds (explicitKernel B h) H where
  smooth := by
    intro t ht _ a
    rw [leg_eq_profile]
    exact h t ht a
  mixture := fun _ ht ht' => leg_mixture B (represents_explicit B h) ht ht'
  gradient := by
    intro t ht ht' a
    rw [leg_eq_profile]
    exact j t ht ht' a

/-- The kernel, normalization, disintegration, radial representation, ambient volume,
periodicity, probability law and domain are constructed here. Smoothness, the
score estimate and the geometric passage estimates are explicit hypotheses. -/
theorem explicit_limit (h : Twice B)
    {T r ε : ι → ℝ} {ρ H s : ℝ} (j : ScoreBound B H) (hh : 0 ≤ H) (hs : 0 < s) (hs' : s < π^2/8)
    (ht : Tendsto T l (𝓝[>] 0)) (hr : Tendsto r l (𝓝 ρ)) (he : Tendsto ε l (𝓝 0))
    (A : ∀ᶠ i in l, ∀ p : Parameters (explicitKernel B h), p.T = T i → p.tilt = r i →
      Nonempty (GateWork rfl (smooth_explicit B h) p (ε i) s)) :
    ∃ p : ι → Parameters (explicitKernel B h),
    (∀ᶠ i in l, (p i).T = T i ∧ (p i).tilt = r i) ∧
    Tendsto (fun i => normalization (p i)) l (𝓝 ((1+exp (-π*ρ))*Pair.prW)) ∧
    Tendsto (fun i => (p i).data.m) l (𝓝 (1/(1+exp (-π*ρ)))) ∧
    Tendsto (fun i => (p i).data.n) l (𝓝 (exp (-π*ρ)/(1+exp (-π*ρ)))) ∧
    let F := fun i => frame rfl (smooth_explicit B h) (p i)
    let gapT := fun i => gap (F i).evaluation (F i).derivative
    Tendsto (fun i => T i ^ ((3:ℝ)/2) * exp (π^2/(8*T i)) * gapT i)
      l (𝓝 (16*√(2*(π^2-4)/(π*(3*π^2-4))) * Real.cosh (π*ρ/2))) ∧
    ∀ᶠ i in l, 0 < gapT i ∧
      IsLeast (quotients (F i).evaluation (F i).derivative) (gapT i) ∧
      (∀ f, gapT i * integratedVariance ((F i).evaluation f) ≤ horizontal (F i).derivative f) ∧
      gapT i = lowValue (F i).evaluation 1 :=
  kernel_limit rfl (smooth_explicit B h) (joined B)
    (disintegration B rfl (represents_explicit B h)) (explicit_bounds B h j) hh hs hs' ht hr he A

end Sew

end Lift
end Vision
end BridgeSpectrum

