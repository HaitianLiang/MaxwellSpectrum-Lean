import PulseInner

/-! A common center selected by the fixed inner cutoff for all radii. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


theorem pulse_cut_integral (hn : 3 ≤ n) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, 0 < ∫ z, cutoff 1 z.val ∂maxwellMeasure hn T := by
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  filter_upwards [self_mem_nhdsWithin,pulse_well_mass hn (by norm_num : (0:ℝ)<1/4) le_rfl]
    with T ht h
  have ht' : 0 < T := ht
  haveI := maxwell_probability hn ht'
  let S := pulseWell (1/4) (originIndex hn)
  have hS : MeasurableSet S := (well_meas hn _ _).diff (exterior_meas _ _)
  have hi : Integrable (fun z : State n => cutoff 1 z.val) (maxwellMeasure hn T) :=
    (entry_mem hn ht' (cutoff_smooth n zero_lt_one) none).integrable (by norm_num)
  have hx : 0 < (maxwellMeasure hn T).real S := lt_of_lt_of_le (by positivity) (h _)
  refine hx.trans_le (le_trans (le_of_eq ?_) (integral_mono
    ((integrable_const (1:ℝ)).indicator hS) hi ?_))
  · rw [integral_indicator hS,setIntegral_const,smul_eq_mul,mul_one]
  intro z
  dsimp only
  by_cases hz : z ∈ S
  · rw [Set.indicator_of_mem hz,pulse_cut_one (not_le.mp hz.2)]
  rw [Set.indicator_of_not_mem hz]
  exact (spatialBump n).nonneg

theorem pulse_cut_mean (hn : 3 ≤ n) {T : ℝ} (ht : 0 < T)
    (hp : 0 < ∫ z, cutoff 1 z.val ∂maxwellMeasure hn T) {f : Full n → ℝ} (hf : testClass f) :
    ∃ c : ℝ, pulseMass hn T 1 f c ≤ physicalVariance hn T (pulseInner f c) := by
  haveI := maxwell_probability hn ht
  let μ := maxwellMeasure hn T
  let a (z : State n) := cutoff 1 z.val
  let F (z : State n) := a z * f z.val
  let c := (∫ z, F z ∂μ) / (∫ z, a z ∂μ)
  have ha : Integrable a μ :=
    (entry_mem hn ht (cutoff_smooth n zero_lt_one) none).integrable (by norm_num)
  have hF : Integrable F μ :=
    (entry_mem hn ht (cutoff_smooth n zero_lt_one) none).integrable_mul (entry_mem hn ht hf none)
  have h₀ : (∫ z, pulseInner f c z.val ∂μ) = 0 := by
    have he : (fun z : State n => pulseInner f c z.val) = (fun z => F z - a z * c) := by
      ext z; simp only [F,a,pulseInner,mul_sub]
    rw [he,integral_sub hF (ha.mul_const _),integral_mul_const,mul_div_cancel₀ _ hp.ne',sub_self]
  refine ⟨c,?_⟩
  have hi : Integrable (fun z : State n => (pulseInner f c z.val)^2) μ :=
    (entry_mem hn ht (pulse_inner_test hf c) none).integrable_sq
  unfold physicalVariance
  simp only [show maxwellMeasure hn T = μ from rfl,h₀,sub_zero]
  refine le_trans (le_of_eq ?_) (setIntegral_le_integral (s := pulseBall n 1) hi
    (ae_of_all _ fun _ => sq_nonneg _))
  exact setIntegral_congr_fun (pulseBall_meas _ _) fun z hz => by
    rw [pulseInner,pulse_cut_one (pulseBall_mem.mp hz),one_mul]

end Roots
end MaxwellNetwork
