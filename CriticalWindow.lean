import Admissible

/-! Current top-level theorem. The primitive stochastic and analytic hypotheses are explicit. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
open Pair.Rotating

open Pair
variable {K : Kernel Pose} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot]

/-- From raw times and tilts. The family p is constructed and agrees with the supplied
parameters eventually. The diffusion-specific hypotheses are K, hvol, hK, B, D
and the local conditions in A. -/
theorem critical_window
    (hvol : K.vol = (volume : Measure Pose).restrict fundamental)
    (hK : SmoothKernel K) (B : PinnedGaussian μ) (D : Disintegration K B.noise)
    {T r ε : ι → ℝ} {ρ C s : ℝ} (hc : 0 ≤ C) (hs : 0 < s) (hs' : s < π^2/8)
    (ht : Tendsto T l (𝓝[>] 0)) (hr : Tendsto r l (𝓝 ρ)) (he : Tendsto ε l (𝓝 0))
    (A : ∀ᶠ i in l, ∀ p : Parameters K, p.T = T i → p.tilt = r i →
      Nonempty (Passage hvol hK p C (ε i) s)) :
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
  obtain ⟨p,hp⟩ := parameters hvol ht hr
  have ht' : Tendsto (fun i => (p i).T) l (𝓝[>] 0) := ht.congr' (hp.mono fun _ h => h.1.symm)
  have hr' : Tendsto (fun i => (p i).tilt) l (𝓝 ρ) := hr.congr' (hp.mono fun _ h => h.2.symm)
  obtain ⟨hz,hm,hn⟩ := occupation D ht' hr'
  have hA : ∀ᶠ i in l, Nonempty (Passage hvol hK (p i) C (ε i) s) := by
    filter_upwards [A,hp] with i hi ha
    exact hi _ ha.1 ha.2
  obtain ⟨hlim,hgap⟩ := Lift.projective_limit hvol hK D p hc hs hs' ht' hr' he hA
  refine ⟨p,hp,hz,hm,hn,hlim.congr' ?_,hgap⟩
  filter_upwards [hp] with i hi
  rw [hi.1]

end Lift
end Vision
end BridgeSpectrum

