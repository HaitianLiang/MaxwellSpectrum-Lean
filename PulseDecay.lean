import PulseSeed

/-! A Chernoff bound exponential in the inverse determinant, uniform in both lifted endpoint angles. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (B : PinnedGaussian μ)
variable [IsProbabilityMeasure μ]

theorem pulse_decay (hB : BridgeLaw B) {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) (k : ℕ) (a l : ℝ) :
    pulseLaplace B t a l ((2^k)^2/(t*pulseBase)) ≤
      ENNReal.ofReal (exp (-pulseRate * 2^k)) := by
  induction k generalizing t a l with
  | zero => simpa using pulse_seed B hB ht hu a l
  | succ k ih =>
    have hp := pulseBase_pos
    rw [show -pulseRate*2^(k+1) = -pulseRate*2^k + -pulseRate*2^k by ring,
      exp_add,ENNReal.ofReal_mul (exp_pos _).le,← sq]
    apply pulse_join B hB _ _ _ (by positivity)
    intro b m
    rw [show (2^(k+1))^2/(t*pulseBase)/2 = (2^k)^2/(t/2*pulseBase) by ring]
    exact ih (half_pos ht) (by linarith) b m

def pulseCut := pulseRate * pulseBase / 2

theorem pulseCut_pos : 0 < pulseCut := half_pos (mul_pos pulseRate_pos pulseBase_pos)

theorem pulse_small (hB : BridgeLaw B) {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) (k : ℕ) (a l : ℝ) :
    μ (smallDet B t a l (t*pulseCut/2^k)) ≤
      ENNReal.ofReal (exp (-(pulseRate/2)*2^k)) := by
  let S := smallDet B t a l (t*pulseCut/2^k)
  let L := (2^k)^2/(t*pulseBase)
  let c := pulseRate/2 * 2^k
  let E := ENNReal.ofReal (exp c)
  have hp := pulseBase_pos
  have h : μ S ≤ ∫⁻ ω, E * pulseKernel B t a l L ω ∂μ := by
    rw [← setLIntegral_one,← lintegral_indicator (show MeasurableSet S from small_meas B _ _ _ _)]
    apply lintegral_mono
    intro ω
    by_cases hw : ω ∈ S
    · rw [indicator_of_mem hw]
      dsimp only [E,pulseKernel]
      rw [← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,ENNReal.one_le_ofReal,one_le_exp_iff]
      have hh : (matrix t a l (B.path ω)).det ≤ t*pulseCut/2^k := hw
      have he : L * (t*pulseCut/2^k) = c := by
        unfold L c pulseCut
        field_simp
        ring
      rw [neg_mul,← he]
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left hh (by unfold L; positivity))
    rw [indicator_of_not_mem hw]
    exact bot_le
  rw [lintegral_const_mul _ (pulseKernel_meas B _ _ _ _)] at h
  refine h.trans ((mul_le_mul_left' (pulse_decay B hB ht hu k a l) E).trans ?_)
  rw [show E = ENNReal.ofReal (exp c) by rfl,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
  exact le_of_eq (by unfold c; congr 2; ring)

end Roots
end MaxwellNetwork
