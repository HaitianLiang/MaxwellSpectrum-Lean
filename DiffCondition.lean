import DiffBayes
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-! Disintegration at a prescribed time for every nonnegative joint test, with respect to the actual endpoint marginal. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


variable (m : Measure (State n)) [IsProbabilityMeasure m]

theorem swap_endpoint (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t)
    {F : State n × Full n → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ x, ∫⁻ b, F (x,b.val) ∂walk hn t x ∂m) =
      ∫⁻ z, ∫⁻ x, likelihood hn t (quotientPoint z) x * F (x,quotientPoint z)
        ∂m ∂reference n t := by
  let H := fun x : State n => fun z : Cover n =>
    likelihood hn t (quotientPoint z) x * F (x,quotientPoint z)
  have h : Measurable (Function.uncurry H) :=
    (joint_apply (likelihood_joint hn t) (quotient_meas.comp measurable_snd) measurable_fst).mul
      (hf.comp (measurable_fst.prodMk (quotient_meas.comp measurable_snd)))
  refine Eq.trans ?_ (lintegral_lintegral_swap (f := H) h.aemeasurable)
  apply lintegral_congr
  intro x
  have hm : Measurable (fun b => F (x,b)) := hf.comp (measurable_const.prodMk measurable_id)
  exact walk_likelihood hn ht x hm

theorem endpoint_marginal (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t) {g : Full n → ℝ≥0∞}
    (hg : Measurable g) :
    (∫⁻ x, ∫⁻ b, g b.val ∂walk hn t x ∂m) =
      ∫⁻ z, evidence m hn t (quotientPoint z) * g (quotientPoint z) ∂reference n t := by
  refine (swap_endpoint m hn ht (F := fun p => g p.2) (hg.comp measurable_snd)).trans ?_
  exact lintegral_congr fun z => lintegral_mul_const (μ := m) (g (quotientPoint z)) (likelihood_meas hn t (quotientPoint z))

theorem condition_identity (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t)
    {F : State n × Full n → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ x, ∫⁻ b, F (x,b.val) ∂walk hn t x ∂m) =
      ∫⁻ x, ∫⁻ b, ∫⁻ u, F (u,b.val) ∂posterior m hn t b.val ∂walk hn t x ∂m := by
  haveI := posterior_probability m hn ht
  let g := fun b : Full n => ∫⁻ u, F (u,b) ∂posterior m hn t b
  have hg : Measurable g :=
    Measurable.lintegral_kernel_prod_right' (κ := posterior m hn t)
      (f := fun p => F (p.2,p.1)) (hf.comp measurable_swap)
  refine (swap_endpoint m hn ht hf).trans (Eq.trans ?_ (endpoint_marginal m hn ht hg).symm)
  apply lintegral_congr
  intro z
  have hh : Measurable (fun u => F (u,quotientPoint z)) :=
    hf.comp (measurable_id.prodMk measurable_const)
  exact (bayes_formula m hn ht (quotientPoint z) hh).symm

theorem condition_equivalent (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t) (b : Full n)
    (S : Set (State n)) (hS : MeasurableSet S) :
    posterior m hn t b S = 0 ↔ m S = 0 := by
  change m.withDensity (fun x => likelihood hn t b x / evidence m hn t b) S = 0 ↔ _
  rw [withDensity_apply _ hS]
  constructor
  · intro hz
    have hm := (likelihood_meas hn t b).div (measurable_const (a := evidence m hn t b))
    have h := (lintegral_eq_zero_iff hm).mp hz
    by_contra hS'
    haveI : NeZero (m.restrict S) := ⟨by
      intro he
      apply hS'
      rw [← Measure.restrict_apply_univ S,he]
      rfl⟩
    obtain ⟨x,hx⟩ := h.exists
    exact (ENNReal.div_pos (density_pos hn ht (liftState hn x.val) (liftState hn b)).ne'
      (evidence_range m hn ht b).2.ne).ne' hx
  intro hz
  rw [Measure.restrict_eq_zero.mpr hz]
  simp

end Roots
end MaxwellNetwork
