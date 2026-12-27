import PulseLaplace

/-! A uniform strict Laplace deficit at the natural scale t for every angular lift. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


def pulseBase := thresholdD 1 0 / 4
def pulseRate := (1 - rhoD 1)/2

theorem pulseBase_pos : 0 < pulseBase := div_pos (threshold_pos zero_lt_one _) (by norm_num)
theorem pulseRate_pos : 0 < pulseRate := half_pos (sub_pos.mpr (rho_range zero_lt_one).2)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (B : PinnedGaussian μ)
variable [IsProbabilityMeasure μ]

theorem pulse_seed (hB : BridgeLaw B) {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) (a l : ℝ) :
    pulseLaplace B t a l (1/(t*pulseBase)) ≤ ENNReal.ofReal (exp (-pulseRate)) := by
  let S := smallDet B t a l (t*pulseBase)
  have hS : MeasurableSet S := small_meas B _ _ _ _
  have hs : μ S ≤ ENNReal.ofReal (rhoD 1) := by
    simpa only [S,pulseBase,show t*(thresholdD 1 0/4) = t/4*thresholdD 1 0 by ring,
      pow_zero,pow_one] using small_scaled B hB ht hu 0 a l
  let c := ENNReal.ofReal (1/2)
  have hc : c+c = 1 := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hp := pulseBase_pos
  have hm : pulseLaplace B t a l (1/(t*pulseBase)) ≤ ∫⁻ ω, c + S.indicator (fun _ => c) ω ∂μ := by
    apply lintegral_mono
    intro ω
    simp only [pulseKernel]
    by_cases hw : ω ∈ S
    · rw [indicator_of_mem hw,hc,ENNReal.ofReal_le_one,exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (by simp; positivity) (det_nonneg (leg_continuous B _ _ _ _))
    rw [indicator_of_not_mem hw,add_zero]
    apply ENNReal.ofReal_le_ofReal
    have hd : t*pulseBase < (matrix t a l (B.path ω)).det := not_le.mp hw
    refine le_trans (exp_le_exp.mpr ?_ : exp _ ≤ exp (-1)) ?_
    · rw [neg_mul,neg_le_neg_iff,one_div,inv_mul_eq_div,le_div_iff₀ (by positivity),one_mul]
      exact hd.le
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp (1:ℝ)])
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
    lintegral_indicator_const hS] at hm
  refine hm.trans ((add_le_add le_rfl (mul_le_mul_left' hs c)).trans ?_)
  have hr := (rho_range zero_lt_one).1
  unfold c
  rw [← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_add (by norm_num) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h := Real.add_one_le_exp (-pulseRate)
  unfold pulseRate at *
  linarith

end Roots
end MaxwellNetwork
