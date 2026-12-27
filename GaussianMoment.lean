import BridgeMoment
import Mathlib.Probability.Distributions.Gaussian
import Mathlib.Probability.Moments.MGFAnalytic

/-! The pinned Gaussian marginal implies the fourth-moment hypothesis, including zero variance. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
open Pair.Rotating

open ProbabilityTheory
open scoped NNReal

theorem exp_fourth (v : ℝ) : iteratedDeriv 4 (fun t : ℝ => exp (v*t^2/2)) 0 = 3*v^2 := by
  let F := fun t : ℝ => exp (v*t^2/2)
  let H := fun t : ℝ => v*t
  have hF (x : ℝ) : HasDerivAt F (F x * H x) x := by
    unfold F H
    convert ((((hasDerivAt_id' x).pow 2).const_mul v).div_const 2).exp using 1
    norm_num; ring
  have hH (x : ℝ) : HasDerivAt H v x := by
    simpa [H] using (hasDerivAt_id' x).const_mul v
  have h1 : deriv F = fun x => F x * H x := funext fun x => (hF x).deriv
  have h2 : deriv (fun x => F x * H x) = fun x => F x * (H x^2+v) := by
    funext x
    rw [((hF x).mul (hH x)).deriv]
    ring
  have h3 : deriv (fun x => F x * (H x^2+v)) = fun x => F x * (H x^3+3*v*H x) := by
    funext x
    rw [((hF x).mul (((hH x).pow 2).add_const v)).deriv]
    norm_num; ring
  have h4 := ((hF 0).mul (((hH 0).pow 3).add ((hH 0).const_mul (3*v)))).deriv
  change iteratedDeriv 4 F 0 = _
  rw [iteratedDeriv_succ,iteratedDeriv_succ,iteratedDeriv_succ,iteratedDeriv_succ,
    iteratedDeriv_zero,h1,h2,h3,h4]
  norm_num [H,F]
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem fourth_gaussian {X : Ω → ℝ} {v : ℝ≥0} (hX : μ.map X = gaussianReal 0 v) :
    Integrable (fun ω => (X ω)^4) μ ∧ (∫ ω, (X ω)^4 ∂μ) = 3*(v:ℝ)^2 := by
  have hm : mgf X μ = (fun t : ℝ => exp ((v:ℝ)*t^2/2)) := by
    funext t; simp [mgf_gaussianReal hX]
  have hs : integrableExpSet X μ = univ := by
    apply eq_univ_of_forall
    intro t
    change Integrable (fun ω => exp (t*X ω)) μ
    by_contra h
    have hn : mgf X μ t = 0 := integral_undef h
    rw [hm] at hn
    exact (exp_pos _).ne' hn
  have h0 : (0:ℝ) ∈ interior (integrableExpSet X μ) := by simp [hs]
  refine ⟨integrable_pow_of_mem_interior_integrableExpSet h0 4,?_⟩
  have hz := iteratedDeriv_mgf_zero h0 4
  rw [hm,exp_fourth] at hz
  exact hz.symm

/-- Only one-time laws are used in this part. This is not a definition of a Brownian bridge. -/
structure PinnedGaussian (μ : Measure Ω) where
  path : Ω → ℝ → ℝ
  joint : Measurable (Function.uncurry path)
  cont : ∀ ω, Continuous (path ω)
  pin0 : ∀ ω, path ω 0 = 0
  pin1 : ∀ ω, path ω 1 = 0
  marginal : ∀ u, ∀ hu : u ∈ unitTime, μ.map (fun ω => path ω u) =
    gaussianReal 0 ⟨u*(1-u),mul_nonneg hu.1 (sub_nonneg.mpr hu.2)⟩

def PinnedGaussian.noise (B : PinnedGaussian μ) : Noise μ where
  path := B.path
  joint := B.joint
  cont := B.cont
  pin0 := B.pin0
  pin1 := B.pin1
  fourth := by
    refine ⟨3,fun u hu => ?_⟩
    obtain ⟨hi,he⟩ := fourth_gaussian (B.marginal u hu)
    exact ⟨hi,he.le⟩

end Lift
end Vision
end BridgeSpectrum

