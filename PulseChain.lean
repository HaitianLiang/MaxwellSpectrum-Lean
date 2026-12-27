import PulseScale

/-! A finite chain of contractions. The overlap volume cancels before estimating the cost of the whole chain. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


open Metric

def pulseUnit (n : ℕ) := 4 * ((2:ℝ≥0∞)^spatialDim n * (2*pulseBill n))

theorem pulseUnit_finite (n : ℕ) : pulseUnit n < ⊤ := by
  unfold pulseUnit pulseBill pulseFee pulseFactor pulseLoss driftDim
  repeat' first | apply ENNReal.mul_lt_top | apply ENNReal.pow_lt_top | simp

theorem pulse_one (hn : 3 ≤ n) {T R K u : ℝ} (ht : 0 < T) (H : PulseWindow n (T/2) R K u)
    (hv : speed n (T/2) ≤ 1) (hu : u ≤ 1/2) {f : Full n → ℝ} (hf : testClass f)
    {b : Coord n} {c : ℝ} (hc : driftControl b c) (hb : ‖b‖ ≤ u/16) (hturn : lengthSq b ≤ T/2)
    {a a' : ℝ} (ha : driftScale T ≤ a) (ha' : a ≤ 1)
    (he : driftScale T ≤ a') (he' : a' ≤ 1) (hd : |a-a'| * (R/2) ≤ c*u) :
    driftVolume n T * driftInside hn T (R/2) (pulseDiff f a a') ≤
      pulseUnit n * (pulseToll (T/2) * ENNReal.ofReal (physicalEnergy hn T f)) := by
  haveI : Nonempty (Fin n) := ⟨originIndex hn⟩
  have hr := mul_pos hc.1 H.width
  have h := (pulse_overlap_scaled hn ht ha ha' he he' hr hd hf).trans
    (mul_le_mul_left' (pulse_avg hn ht H hv hu hf hc hb hturn) _)
  have hV : volume (ball (0:Space n) (2*(c*u))) = 2^spatialDim n * volume (ball (0:Space n) (c*u)) := by
    rw [Measure.addHaar_ball volume _ (by positivity : 0 ≤ 2*(c*u)),
      Measure.addHaar_ball volume _ hr.le,mul_pow,ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow hr.le]
    simp only [ENNReal.ofReal_pow (by positivity : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat,spatialDim,mul_assoc]
  refine drift_cancel_le (measure_ball_pos (μ := volume) (0:Space n) hr)
    measure_ball_lt_top (h.trans (le_of_eq ?_))
  rw [hV,pulseBillTotal,pulseUnit]
  ac_rfl

theorem pulse_tel (F : ℕ → ℝ) (N : ℕ) :
    ENNReal.ofReal ((F 0-F N)^2) ≤
      (N:ℝ≥0∞) * ∑ i ∈ Finset.range N, ENNReal.ofReal ((F i-F (i+1))^2) := by
  have h := sum_mul_sq_le_sq_mul_sq (Finset.range N) (fun _ => (1:ℝ)) (fun i => F i-F (i+1))
  simp only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one,
    Finset.sum_range_sub'] at h
  have hh := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)] at hh
  exact hh

theorem pulse_telescope (hn : 3 ≤ n) {T L : ℝ} {f : Full n → ℝ} (hf : testClass f)
    (a : ℕ → ℝ) (N : ℕ) {C : ℝ≥0∞}
    (h : ∀ i ∈ Finset.range N, driftVolume n T * driftInside hn T L (pulseDiff f (a i) (a (i+1))) ≤ C) :
    driftVolume n T * driftInside hn T L (pulseDiff f (a 0) (a N)) ≤ (N:ℝ≥0∞)^2 * C := by
  let S := driftRegion n L
  let F (i : ℕ) (z : State n) := S.indicator (pulseDiff f (a i) (a (i+1))) z.val
  have hm (i) : Measurable (F i) :=
    ((pulseDiff_meas hn hf _ _).indicator (driftRegion_meas _ _)).comp measurable_subtype_coe
  have hx (z : State n) : S.indicator (pulseDiff f (a 0) (a N)) z.val ≤
      N * ∑ i ∈ Finset.range N, F i z := by
    by_cases hz : z.val ∈ S
    · simp only [F,Set.indicator_of_mem hz]
      exact pulse_tel (fun i => f (shrinkPoint (a i) z.val)) N
    simp [hz]
  have hh := lintegral_mono (μ := maxwellMeasure hn T) hx
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun i _ => hm i),
    lintegral_finset_sum _ (fun i _ => hm i)] at hh
  refine (mul_le_mul_left' hh _).trans ?_
  rw [mul_left_comm,Finset.mul_sum,sq,mul_assoc]
  refine mul_le_mul_left' ((sum_le_sum h).trans (le_of_eq ?_)) _
  simp

end Roots
end MaxwellNetwork
