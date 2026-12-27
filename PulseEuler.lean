import PulseGain

/-! An unconditional radial lower bound from dilation. There is no differentiated density or integration-by-parts assumption in this bound. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


theorem pulse_left_max {F : ℝ → ℝ} {r : ℝ} (hd : HasDerivAt F r 1)
    (h : ∀ a : ℝ, 0 < a → a ≤ 1 → F a ≤ F 1) : 0 ≤ r := by
  have ht : Tendsto (slope F 1) (𝓝[<] 1) (𝓝 r) :=
    (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono _ (fun _ hu => ne_of_lt hu))
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)]
    with a ha ha'
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (h a ha' (le_of_lt ha))) (sub_nonpos.mpr (le_of_lt ha))

theorem pulse_euler_mass (hn : 3 ≤ n) {T : ℝ} (ht : 0 < T) {f : Full n → ℝ}
    (hf : testClass f) (hz : pulseExteriorTest f) :
    secondMoment hn T f / T ≤ pulseEuler hn T (pulseDiv f) +
      spatialDim n * pulseDilated hn T (pulseDiv f) 1 := by
  have hd := ((hasDerivAt_id' (1:ℝ)).pow (spatialDim n)).mul
    ((pulse_avg_deriv hn ht (pulse_div_test hn hf)).add
      ((((hasDerivAt_id' (1:ℝ)).const_sub 1).div_const T).mul (pulse_avg_deriv hn ht (pulse_sq_test hf))))
  have hx := pulse_left_max hd (by
    intro a ha hu
    simpa only [one_pow,sub_self,zero_div,zero_mul,add_zero,one_mul] using pulse_gain hn ht ha hu hf hz)
  have he : pulseDilated hn T (fun z => (f z)^2) 1 = secondMoment hn T f :=
    pulse_dilated_one hn _ _
  simp only [he,one_pow,mul_one,one_mul,sub_self,zero_div,zero_mul,add_zero] at hx
  rw [div_mul_eq_mul_div,neg_one_mul,neg_div] at hx
  linarith

theorem pulse_radial_lower (hn : 3 ≤ n) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, ∀ f, testClass f → pulseExteriorTest f →
      secondMoment hn T f ≤ 4*(T/2) * pulseEuler hn T (pulseDiv f) := by
  have hd : Tendsto (fun T : ℝ => T * spatialDim n) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).mul_const
      (spatialDim n : ℝ)
  filter_upwards [self_mem_nhdsWithin,hd.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
    with T ht ha
  have ht' : 0 < T := ht
  intro f hf hz
  have hh := pulse_euler_mass hn ht' hf hz
  rw [div_le_iff₀ ht'] at hh
  have hm : 0 ≤ secondMoment hn T f := integral_nonneg fun _ => sq_nonneg _
  change T * (spatialDim n : ℝ) ≤ 1/2 at ha
  linarith only [hh,mul_le_mul_of_nonneg_right ha hm,mul_le_mul_of_nonneg_left (pulse_div_weight hn ht' hf)
    (show 0 ≤ T * (spatialDim n : ℝ) by positivity)]

end Roots
end MaxwellNetwork
