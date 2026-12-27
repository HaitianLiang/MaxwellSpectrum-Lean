import WindSpectrum

/-! Identification of the two-copy inequality with ordinary real-valued variance, without boundedness hypotheses on the lifted test. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


open Metric

theorem wind_mem (hn : 3 ≤ n) {T : ℝ} (ht : 0 < T) {f : Torus n → ℝ}
    (hf : Continuous (f ∘ project)) :
    MemLp (fun z : State n => f z.val.1) 2 (maxwellMeasure hn T) := by
  haveI := maxwell_probability hn ht
  have hm : Measurable f := by
    simpa only [Function.comp_def,rep_spec] using hf.measurable.comp (rep_meas (originIndex hn))
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : Coord n) (n:ℝ)).exists_bound_of_continuousOn
    hf.continuousOn
  refine MemLp.of_bound (hm.comp measurable_subtype_coe.fst).aestronglyMeasurable C (ae_of_all _ ?_)
  intro z
  have h := hC (representative (originIndex hn) z.val.1)
    (mem_closedBall.mpr (by rw [dist_zero_right]; exact section_bound hn z))
  simpa only [Function.comp_apply,rep_spec] using h

theorem wind_variance_aux {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {F : X → ℝ} (hf : MemLp F 2 μ) (a : ℝ) :
    (∫ x, (a-F x)^2 ∂μ) = a^2 - 2*a*(∫ x, F x ∂μ) + ∫ x, (F x)^2 ∂μ := by
  have hi := hf.integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have h : Integrable (fun x => a^2 - 2*a*F x) μ := (integrable_const _).sub (hi.const_mul _)
  simp_rw [sub_sq]
  rw [integral_add h hf.integrable_sq,
    integral_sub (integrable_const _) (hi.const_mul _),integral_const_mul,integral_const]
  simp

theorem wind_variance_identity {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {F : X → ℝ} (hf : MemLp F 2 μ) :
    (∫⁻ x, ∫⁻ y, ENNReal.ofReal ((F x - F y)^2) ∂μ ∂μ) =
    ENNReal.ofReal (2 * ∫ x, (F x - ∫ y, F y ∂μ)^2 ∂μ) := by
  let m := ∫ y, F y ∂μ
  let Q := ∫ y, (F y)^2 ∂μ
  have h (x) : (∫⁻ y, ENNReal.ofReal ((F x - F y)^2) ∂μ) =
      ENNReal.ofReal ((F x)^2 - 2*F x*m + Q) := by
    have hh : Integrable (fun y => (F x - F y)^2) μ := ((memLp_const (F x)).sub hf).integrable_sq
    rw [← ofReal_integral_eq_lintegral_ofReal hh
      (ae_of_all _ fun _ => sq_nonneg _),wind_variance_aux hf]
  have hI := ((hf.integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)).const_mul 2).mul_const m
  have hi : Integrable (fun x => (F x)^2 - 2*F x*m + Q) μ :=
    (hf.integrable_sq.sub hI).add (integrable_const _)
  have hp (x) : 0 ≤ (F x)^2 - 2*F x*m + Q := by
    rw [← show (∫ y, (F x - F y)^2 ∂μ) = (F x)^2 - 2*F x*m + Q from wind_variance_aux hf _]
    exact integral_nonneg fun _ => sq_nonneg _
  have hj : Integrable (fun x => (F x)^2 - 2*F x*m) μ := hf.integrable_sq.sub hI
  simp_rw [h]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hp),
    integral_add hj (integrable_const _),
    integral_sub hf.integrable_sq hI,integral_mul_const,integral_const_mul,integral_const,
    show μ.real Set.univ = 1 by simp,one_smul]
  simp_rw [sub_sq_comm (F _) (∫ y, F y ∂μ)]
  rw [wind_variance_aux hf]
  unfold m Q
  congr 1
  ring

theorem windOsc_real (hn : 3 ≤ n) {T : ℝ} (ht : 0 < T) {f : Torus n → ℝ} (hf : WindSmooth f) :
    windOsc hn T f = ENNReal.ofReal (2 * physicalVariance hn T (fun z => f z.1)) := by
  haveI := maxwell_probability hn ht
  exact wind_variance_identity (wind_mem hn ht (f := f) (ContDiff.continuous hf))

end Roots
end MaxwellNetwork
