import Constant

/-! Entry point for the conditional projective midpoint theorem.
The four form estimates and the two mass estimates remain analytic inputs.
Constant membership and zero energy are proved from smooth spatial cutoffs. -/
noncomputable section
open MeasureTheory Filter Real
open scoped Topology
namespace BridgeSpectrum
namespace Vision
open Pair

variable {K : Kernel Pose} {hvol : K.vol = (volume : Measure Pose).restrict fundamental}
  {p : Parameters K} {δ s : ℝ}

/-- Estimates on actual periodic smooth functions and one domain test. -/
structure Estimates (R : Regular (law_chart hvol p)) (δ s : ℝ) where
  a : (closedFrame R).domain →L[ℝ] ℝ
  z : (closedFrame R).domain →L[ℝ] ℝ
  step : (closedFrame R).domain
  d0 : 0 ≤ δ
  localize : ∀ x : smooth, ‖(closedFrame R).eval x -
    (a ((closedFrame R).test x) • ind p.law (sector_measurable p.angle) +
     z ((closedFrame R).test x) • ind p.law (sector_measurable p.angle).compl)‖ ≤
    δ * ‖(closedFrame R).eval x‖ + Real.sqrt (Real.exp (s/p.T) * ∑ i,
      ‖(closedFrame R).grad i x‖^2)
  lower : ∀ x : smooth, p.data.gate *
    (a ((closedFrame R).test x) - z ((closedFrame R).test x))^2 ≤
      (1+δ)*(∑ i, ‖(closedFrame R).grad i x‖^2)
  trial : ‖(closedFrame R).evaluation step - ind p.law (sector_measurable p.angle).compl‖^2 ≤
    δ^2 * Pair.variance p.data.m p.data.n
  upper : (∑ i, ‖(closedFrame R).derivative i step‖^2) ≤ (1+δ)*p.data.gate

theorem Estimates.bounds {R : Regular (law_chart hvol p)} (A : Estimates (hvol := hvol) R δ s) :
    Nonempty ((closedFrame R).Bounds (sector_measurable p.angle)
      p.data.gate δ (Real.exp (s/p.T))) := by
  obtain ⟨e,he,hd⟩ := constant_in_domain R
  exact ⟨⟨p.plus,p.minus,A.a,A.z,e,A.step,he,hd,A.d0,
    Real.exp_pos _,A.localize,A.lower,A.trial,A.upper⟩⟩

/-- The top-level theorem is conditional. A symmetric transition density K,
density and adjoint tests, the two Laplace estimates and Estimates must
be proved for the diffusion to obtain an unconditional application. -/
theorem projective {ι : Type*} {l : Filter ι}
    (hvol : K.vol = (volume : Measure Pose).restrict fundamental)
    (p : ι → Parameters K) {s ρ : ℝ} {δ : ι → ℝ}
    (R : ∀ i, Regular (law_chart hvol (p i)))
    (hs : s < π^2/8)
    (ht : Tendsto (fun i => (p i).T) l (𝓝[>] (0:ℝ)))
    (hr : Tendsto (fun i => (p i).tilt) l (𝓝 ρ))
    (hp : Tendsto (fun i => (p i).data.m/(p i).data.plus) l (𝓝 1))
    (hm : Tendsto (fun i => (p i).data.n/(p i).data.minus) l (𝓝 1))
    (hd : Tendsto δ l (𝓝 0))
    (A : ∀ᶠ i in l, Nonempty (Estimates (hvol := hvol) (R i) (δ i) s)) :
    let F := fun i => closedFrame (R i)
    let gapT := fun i => gap (F i).evaluation (F i).derivative
    Tendsto (fun i => (p i).T ^ ((3:ℝ)/2) * Real.exp (π^2/(8*(p i).T)) * gapT i)
      l (𝓝 (16*√(2*(π^2-4)/(π*(3*π^2-4))) * Real.cosh (π*ρ/2))) ∧
    ∀ᶠ i in l, 0 < gapT i ∧
      IsLeast (quotients (F i).evaluation (F i).derivative) (gapT i) ∧
      (∀ f, gapT i * integratedVariance ((F i).evaluation f) ≤ horizontal (F i).derivative f) ∧
      gapT i = lowValue (F i).evaluation 1 := by
  exact midpoint_gap hvol p R hs ht hr hp hm hd (A.mono fun _ a => a.some.bounds)

end Vision
end BridgeSpectrum
