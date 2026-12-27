import LegBounds

/-! Reduction to heat-kernel statements, local equilibration and two gate energy estimates. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
open Pair.Rotating

open Pair Radial
variable {K : Kernel Pose} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot]

structure GateWork (hvol : K.vol = (volume : Measure Pose).restrict fundamental)
    (hK : SmoothKernel K) (p : Parameters K) (ε s : ℝ) where
  plus : Anchor
  minus : Anchor
  u : (frame hvol hK p).domain
  flat : Plateau p ((frame hvol hK p).evaluation u)
  chain : ∀ f : smooth, squareOn outsideᶜ ((frame hvol hK p).eval f -
    coarse p.law (sector_measurable p.angle) (plus.mean f) (minus.mean f)) ≤
      (exp (s/p.T)/4) * dirichlet p f
  lower : ∀ f : smooth, p.data.gate * (plus.mean f - minus.mean f)^2 ≤ (1+ε)*dirichlet p f
  upper : (∑ i, ‖(frame hvol hK p).derivative i u‖^2) ≤ (1+ε)*p.data.gate


def GateWork.passage {p : Parameters K}
    {hvol : K.vol = (volume : Measure Pose).restrict fundamental}
    {hK : SmoothKernel K} {H ε s : ℝ}
    (W : GateWork hvol hK p ε s) (J : LegBounds K H) (hp : p.T ≤ 1) (hh : 0 ≤ H) :
    Passage hvol hK p (tailFactor (4*H)) ε s where
  plus := W.plus
  minus := W.minus
  D := outsideᶜ
  measurable := borel.compl
  u := W.u
  flat := W.flat
  tail := by
    rw [compl_compl]
    exact (J.scores p hp).tail hvol hK hp (by positivity)
  chain := W.chain
  lower := W.lower
  upper := W.upper

/-- Analytic endpoint of the current development. No mass limit, domain
regularity, tail estimate or trial norm estimate is taken as a premise.
The heat kernel, disintegration, compact chain and gate energies remain inputs. -/
theorem kernel_limit
    (hvol : K.vol = (volume : Measure Pose).restrict fundamental)
    (hK : SmoothKernel K) (B : PinnedGaussian μ) (D : Disintegration K B.noise)
    {T r ε : ι → ℝ} {ρ H s : ℝ} (J : LegBounds K H) (hh : 0 ≤ H) (hs : 0 < s) (hs' : s < π^2/8)
    (ht : Tendsto T l (𝓝[>] 0)) (hr : Tendsto r l (𝓝 ρ)) (he : Tendsto ε l (𝓝 0))
    (A : ∀ᶠ i in l, ∀ p : Parameters K, p.T = T i → p.tilt = r i →
      Nonempty (GateWork hvol hK p (ε i) s)) :
    ∃ p : ι → Parameters K,
    (∀ᶠ i in l, (p i).T = T i ∧ (p i).tilt = r i) ∧
    Tendsto (fun i => normalization (p i)) l (𝓝 ((1+exp (-π*ρ))*Pair.prW)) ∧
    Tendsto (fun i => (p i).data.m) l (𝓝 (1/(1+exp (-π*ρ)))) ∧
    Tendsto (fun i => (p i).data.n) l (𝓝 (exp (-π*ρ)/(1+exp (-π*ρ)))) ∧
    let F := fun i => frame hvol hK (p i)
    let gapT := fun i => gap (F i).evaluation (F i).derivative
    Tendsto (fun i => T i ^ ((3:ℝ)/2) * exp (π^2/(8*T i)) * gapT i)
      l (𝓝 (16*√(2*(π^2-4)/(π*(3*π^2-4))) * Real.cosh (π*ρ/2))) ∧
    ∀ᶠ i in l, 0 < gapT i ∧
      IsLeast (quotients (F i).evaluation (F i).derivative) (gapT i) ∧
      (∀ f, gapT i * integratedVariance ((F i).evaluation f) ≤ horizontal (F i).derivative f) ∧
      gapT i = lowValue (F i).evaluation 1 := by

  have hc : 0 ≤ tailFactor (4*H) := le_trans (by norm_num) (factor_ge (by positivity))
  apply critical_window hvol hK B D hc hs hs' ht hr he
  filter_upwards [A,(tendsto_nhdsWithin_iff.mp ht).1.eventually (gt_mem_nhds zero_lt_one)]
    with i ha hi
  intro p h₁ h₂
  have hp : p.T ≤ 1 := h₁.le.trans (le_of_lt hi)
  exact ⟨(ha p h₁ h₂).some.passage J hp hh⟩

end Lift
end Vision
end BridgeSpectrum
