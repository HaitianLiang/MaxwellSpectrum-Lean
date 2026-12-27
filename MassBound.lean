import MassEvent

/-! Integration and cancellation of the common dimensional factor in the conditional probability bound. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


def angularLoss (n : ℕ) (η : ℝ) :=
  ratioCost n * ENNReal.ofReal (√(π*(2*η⁻¹))) ^ n

theorem angularLoss_finite (hn : 3 ≤ n) (η : ℝ) : angularLoss n η < ⊤ :=
  ENNReal.mul_lt_top (ENNReal.mul_lt_top
    (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
      (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)) (loss_finite hn))
    (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)

theorem integrated_penalty (hn : 3 ≤ n) {T η H a : ℝ} {b : Coord n} {S : Set (Torus n)}
    (ht : 0 < T) (hu : speed n (T/2) ≤ 1) (he : 0 < η) (he' : η ≤ 1)
    (hs : T/2 ≤ η) (ha : a = (1-η)*H) (hS : MeasurableSet S) (h : highCost b S H) :
    ENNReal.ofReal (T/2)^n * (massFactor hn T b * midBridge hn T (b,0) (angularEvent S)) ≤
      prefloor n (T/2) * (angularLoss n η * ENNReal.ofReal (exp (-a/T))) := by
  have hm : Measurable (fun x => stdWeight x * (angularSum hn (T/2) b (offset (T/2) x) *
      signal S (project (offset (T/2) x)))) :=
    stdWeight_meas.mul (((angular_meas hn _ _).comp (offset_meas _)).mul
      ((measurable_const.indicator hS).comp (project_meas.comp (offset_meas _))))
  rw [event_formula hn ht _ hS,← lintegral_const_mul _ hm]
  refine (lintegral_mono (fun x => pointwise_penalty hn (half_pos ht) hu he he' hs ha h x)).trans
    (le_of_eq ?_)
  rw [lintegral_const_mul _ (radial_meas _),radial_volume (inv_pos.mpr he),
    mul_div_cancel₀ T (by norm_num : (2:ℝ) ≠ 0),angularLoss]
  ac_rfl

theorem mass_real_bound (hn : 3 ≤ n) {T η H a : ℝ} {S : Set (Torus n)} (i : Fin n)
    (ht : 0 < T) (hu : speed n (T/2) ≤ 1) (he : 0 < η) (he' : η ≤ 1)
    (hs : T/2 ≤ η) (ha : a = (1-η)*H) (hS : MeasurableSet S) (h : highCost (ray i) S H) :
    (maxwellMeasure hn T).real (angularEvent S) ≤
      (angularLoss n η).toReal / (baseline n).toReal *
      (exp ((actionMin n - a)/T) / (T/2)^n) := by
  have hh := integrated_penalty hn ht hu he he' hs ha hS h
  rw [maxwell_same] at hh
  have hv := (mul_le_mul_left'
    (mul_le_mul_right' (factor_ray hn ht i) (maxwellMeasure hn T (angularEvent S)))
    (ENNReal.ofReal (T/2)^n)).trans hh
  have hc := ENNReal.toReal_mono (ENNReal.mul_lt_top (prefloor_finite n (T/2))
    (ENNReal.mul_lt_top (angularLoss_finite hn η) ENNReal.ofReal_lt_top)).ne hv
  simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal (half_pos ht).le,
    ENNReal.toReal_ofReal (exp_pos _).le] at hc
  have hp := ENNReal.toReal_pos (prefloor_pos n (half_pos ht)).ne' (prefloor_finite n _).ne
  have hd := ENNReal.toReal_pos (baseline_pos n).ne' (baseline_finite n).ne
  rw [Measure.real,show (actionMin n-a)/T = -a/T - (-actionMin n/T) by ring,Real.exp_sub]
  apply le_of_mul_le_mul_left _ (show 0 < (prefloor n (T/2)).toReal * (baseline n).toReal *
      exp (-actionMin n/T) * (T/2)^n by positivity)
  convert hc using 1
  · ring
  · field_simp
    ring

end Roots
end MaxwellNetwork
