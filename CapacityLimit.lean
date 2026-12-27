import SlabIntegral

/-! Sharp spectral asymptotics conditional only on the compact chain and an estimate involving only the density. -/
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
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Wiener μ) {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]


structure ChainData {K : Kernel Pose} (hvol : K.vol = (volume : Measure Pose).restrict fundamental)
    (hK : SmoothKernel K) (p : Parameters K) (s : ℝ) where
  plus : Anchor
  minus : Anchor
  chain : ∀ f : smooth, squareOn outsideᶜ ((frame hvol hK p).eval f -
    coarse p.law (sector_measurable p.angle) (plus.mean f) (minus.mean f)) ≤
      (exp (s/p.T)/4) * dirichlet p f

/-- Only scalar integrals of the given density and its reciprocal occur here. -/
def Capacity {K : Kernel Pose} (p : Parameters K) (δ s : ℝ) : Prop :=
  ∃ S : Trial.Strips p, S.windows (Trial.allowance p δ s) ∧
    (1-δ)*p.data.gate ≤ S.conductance

theorem by_capacity {K : Kernel Pose}
    {hvol : K.vol = (volume : Measure Pose).restrict fundamental} {hK : SmoothKernel K}
    {p : Parameters K} {δ s : ℝ} (D : ChainData hvol hK p s)
    (hδ : 0 < δ) (hu : δ ≤ 1/2) (J : Capacity p δ s) :
    Nonempty (LocalLower hvol hK p (7*δ) s) := by
  obtain ⟨S,hW,hC⟩ := J
  exact ⟨D.plus,D.minus,D.chain,fun f =>
    S.lower f _ _ hK hvol hδ hu hW hC (D.chain f)⟩

theorem gap_from_capacity [l.NeBot]
    {T r ε : ι → ℝ} {ρ s : ℝ}
    (hs : 0 < s) (hs' : s < π^2/8)
    (ht : Tendsto T l (𝓝[>] 0)) (hr : Tendsto r l (𝓝 ρ)) (he : Tendsto ε l (𝓝[>] 0))
    (G : ∀ᶠ i in l, ∀ p : Parameters (explicitKernel (pinned A) (Regularity.twice_wiener A)), p.T = T i → p.tilt = r i →
      Nonempty (ChainData rfl (smooth_explicit (pinned A) (Regularity.twice_wiener A)) p s) ∧ Capacity p (ε i) s) :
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
      gapT i = lowValue (F i).evaluation 1 := by
  obtain ⟨he',h₀⟩ := tendsto_nhdsWithin_iff.mp he
  have hh := he'.const_mul 7
  rw [mul_zero] at hh
  apply gap_from_local_lower A hs hs' ht hr hh
  filter_upwards [G,h₀,he'.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with i hi hu hv
  intro p hp hq
  obtain ⟨⟨D⟩,hC⟩ := hi p hp hq
  exact by_capacity D hu hv.le hC

end Sew
end Lift
end Vision
end BridgeSpectrum
