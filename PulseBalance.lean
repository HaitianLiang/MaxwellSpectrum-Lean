import PulseUniformMass

/-! Exact centering identity and an estimate by a local second moment plus twice the variance remaining outside. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


def pulseMean (hn : 3 ≤ n) (T : ℝ) (f : Full n → ℝ) :=
  ∫ z, f z.val ∂maxwellMeasure hn T

def pulseLost (hn : 3 ≤ n) (T R : ℝ) (f : Full n → ℝ) :=
  ∫ z in exterior n R, (f z.val-pulseMean hn T f)^2 ∂maxwellMeasure hn T

theorem pulse_balance (hn : 3 ≤ n) {T : ℝ} (ht : 0 < T) {f : Full n → ℝ}
    (hf : testClass f) (c : ℝ) :
    (∫ z, (f z.val-c)^2 ∂maxwellMeasure hn T) =
      physicalVariance hn T f + (pulseMean hn T f-c)^2 := by
  haveI := maxwell_probability hn ht
  let μ := maxwellMeasure hn T
  let m := pulseMean hn T f
  let g := fun z : State n => f z.val-m
  have hi : Integrable (fun z : State n => f z.val) μ :=
    (entry_mem hn ht hf none).integrable (by norm_num)
  have hg : Integrable g μ := hi.sub (integrable_const m)
  have h₀ : (∫ z, g z ∂μ) = 0 := by
    rw [show g = (fun z : State n => f z.val-m) by rfl,integral_sub hi (integrable_const _),
      integral_const,show μ.real Set.univ = 1 by simp,one_smul]
    exact sub_self _
  have he : (fun z : State n => (f z.val-c)^2) =
      fun z => (f z.val-m)^2 + 2*(m-c)*g z + (m-c)^2 := by ext z; unfold g; ring
  have hu : Integrable (fun z : State n => (f z.val-m)^2 + 2*(m-c)*g z) μ :=
    (pulseMass_int hn ht hf m).add (hg.const_mul _)
  change (∫ z, (f z.val-c)^2 ∂μ) = _
  rw [he,integral_add hu (integrable_const _),
    integral_add (pulseMass_int hn ht hf m) (hg.const_mul _),integral_const_mul,h₀,mul_zero,
    add_zero,integral_const,show μ.real Set.univ = 1 by simp,one_smul]
  rfl

theorem pulse_balance_tail (hn : 3 ≤ n) {T R : ℝ} (ht : 0 < T)
    (hr : (maxwellMeasure hn T).real (exterior n R) ≤ 1/2)
    {f : Full n → ℝ} (hf : testClass f) (c : ℝ) :
    physicalVariance hn T f ≤ pulseMass hn T R f c + 2 * pulseLost hn T R f := by
  haveI := maxwell_probability hn ht
  let m := pulseMean hn T f
  let S := exterior n R
  let μ := maxwellMeasure hn T
  have h := pulse_balance hn ht hf c
  rw [← integral_add_compl (exterior_meas n R) (pulseMass_int hn ht hf c)] at h
  have he : (∫ z in S, (f z.val-c)^2 ∂μ) ≤
      2 * pulseLost hn T R f + μ.real S * (m-c)^2*2 := by
    have hi := (pulseMass_int hn ht hf m).integrableOn (s := S)
    have hh : (∫ z in S, (f z.val-c)^2 ∂μ) ≤
        ∫ z in S, 2*(f z.val-m)^2 + 2*(m-c)^2 ∂μ :=
      integral_mono (pulseMass_int hn ht hf c).restrict
        ((hi.const_mul _).add (integrable_const _))
        (fun z => by dsimp; nlinarith [sq_nonneg (f z.val-2*m+c)])
    rw [integral_add (hi.const_mul _) (integrable_const _),integral_const_mul,
      setIntegral_const,smul_eq_mul] at hh
    exact hh.trans (le_of_eq (by unfold pulseLost; unfold S μ m; ring))
  have ha := mul_le_mul_of_nonneg_right hr (sq_nonneg (m-c))
  change (∫ z in S, (f z.val-c)^2 ∂μ) + pulseMass hn T R f c =
    physicalVariance hn T f + (m-c)^2 at h
  change μ.real S * (m-c)^2 ≤ _ at ha
  linarith only [h,he,ha]

end Roots
end MaxwellNetwork
