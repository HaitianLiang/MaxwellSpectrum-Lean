import PairIdentity
import SewnLimit

/-! Limits for the Gaussian endpoint model driven by a continuous Wiener process. The spectral conclusion retains analytic assumptions. -/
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

/-- The single-leg law, the conditional Laplace transform and the two-leg identity
are proved from the specified Wiener finite-dimensional distributions. -/
structure EndpointModel (A : Wiener μ) : Prop where
  unit : ∀ t, 0 < t → ∀ p, (∫⁻ z, transition (pinned A) t p z ∂base) = 1
  conditional : ∀ t, 0 < t → ∀ a, ∀ᵐ ω ∂μ,
    let φ := theta t a (A.W ω)
    let P := planar (2*t) (covariance φ)
    IsProbabilityMeasure P ∧
    ∀ u v : ℝ, (∫⁻ q, ENNReal.ofReal (exp (u*q.1+v*q.2)) ∂P) =
      ENNReal.ofReal (exp (t/2*(∫ s in unitTime, sample φ u v s)))
  endpoint : ∀ t, 0 < t → ∀ a, ∀ f : Pose → ℝ≥0∞, Measurable f → (∀ z, f (translate z) = f z) →
    (∫⁻ z, transition (pinned A) t (target a) z * f z ∂base) =
    ∫⁻ ω, ∫⁻ q, f (pose q (theta t a (A.W ω) 1))
      ∂planar (2*t) (covariance (theta t a (A.W ω))) ∂μ
  pairing : ∀ t, 0 < t → ∀ d, (∫⁻ z, transition (pinned A) (t/2) origin z *
    transition (pinned A) (t/2) (target d) z ∂base) = transition (pinned A) t origin (target d)
  midpoint : ∀ t, 0 < t → ∀ d,
    law (pinned A) t d = (transition (pinned A) t origin (target d))⁻¹ •
      base.withDensity (fun z => transition (pinned A) (t/2) origin z *
        transition (pinned A) (t/2) (target d) z)

theorem endpoint_model : EndpointModel A where
  unit := fun _ ht => transition_unit _ ht
  conditional := fun _ ht a => conditional_plane A ht a
  endpoint := fun _ ht a _ hf hp => wiener_endpoint A ht a hf hp
  pairing := fun _ ht => convolution_center _ (pinned_law A) ht
  midpoint := fun _ ht => exact_law _ (pinned_law A) ht

/-- No smoothness, score, spectral or passage estimates in this result. -/
theorem wiener_mass {T r : ι → ℝ} {ρ : ℝ}
    (ht : Tendsto T l (𝓝[>] 0)) (hr : Tendsto r l (𝓝 ρ)) :
    let B := pinned A
    let d := fun i => π/2-T i*r i
    EndpointModel A ∧
    (∀ᶠ i in l, IsProbabilityMeasure (law B (T i) (d i))) ∧
    Tendsto (fun i => massScale (T i) (d i) * (transition B (T i) origin (target (d i))).toReal)
      l (𝓝 ((1+exp (-π*ρ))*Pair.prW)) ∧
    Tendsto (fun i => (law B (T i) (d i)).real (sectorPlus (d i)))
      l (𝓝 (1/(1+exp (-π*ρ)))) ∧
    Tendsto (fun i => (law B (T i) (d i)).real (sectorPlus (d i))ᶜ)
      l (𝓝 (exp (-π*ρ)/(1+exp (-π*ρ)))) := by
  obtain ⟨hp,_,hm,hn⟩ := raw_limits (pinned A) ht hr
  exact ⟨endpoint_model A,hp,heat_limit _ (pinned_law A) ht hr,hm,hn⟩

theorem frame_law (h : Twice (pinned A)) (p : Parameters (explicitKernel (pinned A) h)) :
    p.law = law (pinned A) p.T p.angle := by
  have he : (explicitKernel (pinned A) h).normalizer p.T origin (target p.angle) =
      transition (pinned A) p.T origin (target p.angle) :=
    (endpoint_model A).pairing p.T p.time p.angle
  rw [Parameters.law,Kernel.mid,he,(endpoint_model A).midpoint p.T p.time p.angle]
  rfl

/-- Conditional spectral endpoint for the same model and the actual normalized
midpoint law. Three analytic inputs remain: Twice, ScoreBound and GateWork. -/
theorem wiener_gap [l.NeBot] (h : Twice (pinned A))
    {T r ε : ι → ℝ} {ρ H s : ℝ} (j : ScoreBound (pinned A) H)
    (hh : 0 ≤ H) (hs : 0 < s) (hs' : s < π^2/8)
    (ht : Tendsto T l (𝓝[>] 0)) (hr : Tendsto r l (𝓝 ρ)) (he : Tendsto ε l (𝓝 0))
    (G : ∀ᶠ i in l, ∀ p : Parameters (explicitKernel (pinned A) h), p.T = T i → p.tilt = r i →
      Nonempty (GateWork rfl (smooth_explicit (pinned A) h) p (ε i) s)) :
    let B := pinned A
    let d := fun i => π/2-T i*r i
    EndpointModel A ∧
    Tendsto (fun i => massScale (T i) (d i) * (transition B (T i) origin (target (d i))).toReal)
      l (𝓝 ((1+exp (-π*ρ))*Pair.prW)) ∧
    Tendsto (fun i => (law B (T i) (d i)).real (sectorPlus (d i)))
      l (𝓝 (1/(1+exp (-π*ρ)))) ∧
    Tendsto (fun i => (law B (T i) (d i)).real (sectorPlus (d i))ᶜ)
      l (𝓝 (exp (-π*ρ)/(1+exp (-π*ρ)))) ∧
    ∃ p : ι → Parameters (explicitKernel B h),
    (∀ᶠ i in l, (p i).T = T i ∧ (p i).tilt = r i ∧ (p i).law = law B (T i) (d i)) ∧
    let F := fun i => frame rfl (smooth_explicit B h) (p i)
    let gapT := fun i => gap (F i).evaluation (F i).derivative
    Tendsto (fun i => T i ^ ((3:ℝ)/2) * exp (π^2/(8*T i)) * gapT i)
      l (𝓝 (16*√(2*(π^2-4)/(π*(3*π^2-4))) * Real.cosh (π*ρ/2))) ∧
    ∀ᶠ i in l, 0 < gapT i ∧
      IsLeast (quotients (F i).evaluation (F i).derivative) (gapT i) ∧
      (∀ f, gapT i * integratedVariance ((F i).evaluation f) ≤ horizontal (F i).derivative f) ∧
      gapT i = lowValue (F i).evaluation 1 := by
  obtain ⟨hm,_,hz,hp,hn⟩ := wiener_mass A ht hr
  obtain ⟨p,hq,_,_,_,hlim,hgap⟩ := explicit_limit (pinned A) h j hh hs hs' ht hr he G
  refine ⟨hm,hz,hp,hn,p,?_,hlim,hgap⟩
  filter_upwards [hq] with i hi
  refine ⟨hi.1,hi.2,?_⟩
  rw [frame_law A h,Parameters.angle,hi.1,hi.2]

end Sew

end Lift
end Vision
end BridgeSpectrum

