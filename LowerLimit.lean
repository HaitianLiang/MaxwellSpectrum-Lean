import DynamicsLimit
import SharpTrial

/-! Sharp spectral asymptotics conditional only on the compact local estimate and lower conductance bound. -/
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


structure LocalLower {K : Kernel Pose} (hvol : K.vol = (volume : Measure Pose).restrict fundamental)
    (hK : SmoothKernel K) (p : Parameters K) (ε s : ℝ) where
  plus : Anchor
  minus : Anchor
  chain : ∀ f : smooth, squareOn outsideᶜ ((frame hvol hK p).eval f -
    coarse p.law (sector_measurable p.angle) (plus.mean f) (minus.mean f)) ≤
      (exp (s/p.T)/4) * dirichlet p f
  lower : ∀ f : smooth, p.data.gate * (plus.mean f - minus.mean f)^2 ≤ (1+ε)*dirichlet p f

theorem complete_gates {K : Kernel Pose} {hvol : K.vol = (volume : Measure Pose).restrict fundamental}
    {hK : SmoothKernel K} {p : Parameters K} {ε δ s : ℝ}
    (W : LocalLower hvol hK p ε s) (trial : Trial.trialAt hvol hK p (1+δ)) :
    Nonempty (GateWork hvol hK p (max ε δ) s) := by
  obtain ⟨u,hu,hE⟩ := trial
  refine ⟨W.plus,W.minus,u,hu,W.chain,?_,hE.trans
    (mul_le_mul_of_nonneg_right (add_le_add_left (le_max_right _ _) _) p.data.gate_pos.le)⟩
  intro f
  have he : 0 ≤ dirichlet p f := Finset.sum_nonneg fun _ _ =>
    integral_nonneg fun _ => sq_nonneg _
  exact (W.lower f).trans
    (mul_le_mul_of_nonneg_right (add_le_add_left (le_max_left _ _) _) he)

theorem gap_from_local_lower [l.NeBot]
    {T r ε : ι → ℝ} {ρ s : ℝ}
    (hs : 0 < s) (hs' : s < π^2/8)
    (ht : Tendsto T l (𝓝[>] 0)) (hr : Tendsto r l (𝓝 ρ)) (he : Tendsto ε l (𝓝 0))
    (G : ∀ᶠ i in l, ∀ p : Parameters (explicitKernel (pinned A) (Regularity.twice_wiener A)), p.T = T i → p.tilt = r i →
      Nonempty (LocalLower rfl (smooth_explicit (pinned A) (Regularity.twice_wiener A)) p (ε i) s)) :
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
  obtain ⟨δ,hδ,hU⟩ := Trial.wiener_sharp_upper A ht hr
  have hx := he.max hδ
  rw [max_self] at hx
  apply gap_from_gates A hs hs' ht hr hx
  filter_upwards [G,hU] with i hi hu
  intro p hp hq
  exact complete_gates (hi p hp hq).some (hu.2 p hp hq)

end Sew
end Lift
end Vision
end BridgeSpectrum
