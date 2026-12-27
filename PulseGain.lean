import PulseMultiplier

/-! A one-sided bound for the exact dilated expectation. All integrals are taken under the original probability measure. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


theorem pulse_dilated_int (hn : 3 ≤ n) {T a : ℝ} (ht : 0 < T) (ha : 0 < a)
    {f : Full n → ℝ} (hf : testClass f) :
    Integrable (fun z : State n => f (shrinkPoint a z.val)) (maxwellMeasure hn T) := by
  haveI := maxwell_probability hn ht
  exact (entry_mem hn ht (pulse_shrink_test hf ha) none).integrable (by norm_num)

theorem pulse_dilated_one (hn : 3 ≤ n) (T : ℝ) (f : Full n → ℝ) :
    pulseDilated hn T f 1 = ∫ z, f z.val ∂maxwellMeasure hn T := by
  simp [pulseDilated,shrinkPoint]

theorem pulse_div_weight (hn : 3 ≤ n) {T : ℝ} (ht : 0 < T) {f : Full n → ℝ}
    (hf : testClass f) : pulseDilated hn T (pulseDiv f) 1 ≤ secondMoment hn T f := by
  haveI := maxwell_probability hn ht
  have hi : Integrable (fun z : State n => pulseDiv f z.val) (maxwellMeasure hn T) :=
    (entry_mem hn ht (pulse_div_test hn hf) none).integrable (by norm_num)
  rw [pulse_dilated_one]
  refine integral_mono hi (show Integrable (fun z : State n => (f z.val)^2) (maxwellMeasure hn T)
    from (entry_mem hn ht hf none).integrable_sq) fun z => ?_
  exact div_le_self (sq_nonneg _) (pulseSize_ge hn _)

theorem pulse_gain (hn : 3 ≤ n) {T a : ℝ} (ht : 0 < T) (ha : 0 < a) (hu : a ≤ 1)
    {f : Full n → ℝ} (hf : testClass f) (hz : pulseExteriorTest f) :
    a^spatialDim n * (pulseDilated hn T (pulseDiv f) a +
      (1-a)/T * pulseDilated hn T (fun z => (f z)^2) a) ≤ pulseDilated hn T (pulseDiv f) 1 := by
  haveI := maxwell_probability hn ht
  let μ := maxwellMeasure hn T
  have hc : 0 ≤ (1-a)/T := div_nonneg (sub_nonneg.mpr hu) ht.le
  have hi : Integrable (fun z : State n => pulseDiv f z.val) μ :=
    (entry_mem hn ht (pulse_div_test hn hf) none).integrable (by norm_num)
  have hh := pulse_dilated_int hn ht ha (pulse_div_test hn hf)
  have hh' := (pulse_dilated_int hn ht ha (pulse_sq_test hf)).const_mul ((1-a)/T)
  have hF : Integrable (fun z : State n => pulseDiv f (shrinkPoint a z.val) +
      (1-a)/T * (f (shrinkPoint a z.val))^2) μ := hh.add hh'
  have hg := dilation_law hn ht ha hu (full_test_meas hn (pulse_div_test hn hf)).ennreal_ofReal
  have hm : 0 ≤ ∫ z, pulseDiv f z.val ∂μ := integral_nonneg fun _ => pulse_div_nn hn f _
  rw [pulse_dilated_one,← le_inv_mul_iff₀ (by positivity),
    ← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) hm),
    ENNReal.ofReal_mul (by positivity),ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all _ fun _ => pulse_div_nn hn f _)]
  refine le_trans ?_ hg
  unfold pulseDilated
  rw [← integral_const_mul,← integral_add hh hh',
    ofReal_integral_eq_lintegral_ofReal hF (ae_of_all _ fun _ =>
      add_nonneg (pulse_div_nn hn f _) (mul_nonneg hc (sq_nonneg _)))]
  exact lintegral_mono fun z => pulse_gain_point hn ht ha hu hz _

end Roots
end MaxwellNetwork
