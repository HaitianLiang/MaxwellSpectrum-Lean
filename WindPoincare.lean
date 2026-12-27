import WindTransfer

/-! Unconditional angular Poincaré inequality for the actual, normalized, multi-branch midpoint law. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


def windEnergy (hn : 3 ≤ n) (T : ℝ) (f : Torus n → ℝ) :=
  windObservable hn T (windFee hn f)

def windOsc (hn : 3 ≤ n) (T : ℝ) (f : Torus n → ℝ) :=
  windDouble hn T (windDiff f)

def windConstant (n : ℕ) :=
  (windLoss n * n)^2 * ((baseline n)⁻¹ * (3 * (windMoment n * 2)))

theorem windConstant_finite (hn : 3 ≤ n) : windConstant n < ⊤ := by
  refine ENNReal.mul_lt_top (ENNReal.pow_lt_top (ENNReal.mul_lt_top (windLoss_finite hn)
    (by simp))) (ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (baseline_pos n))
    (ENNReal.mul_lt_top (by norm_num) (ENNReal.mul_lt_top (windMoment_finite n) (by norm_num))))

theorem wind_two_cost (hn : 3 ≤ n) {T : ℝ} (ht : 0 < T) (hs : T/2 ≤ 1)
    (i j : Fin n) {f : Torus n → ℝ} (hf : WindSmooth f) :
    windScale hn T * (windScale hn T *
      (∫⁻ p, windDiff f (windPoint (T/2) i p.1) (windPoint (T/2) j p.2) ∂windTwin n)) ≤
    (baseline n)⁻¹ * (3 * (windMoment n * 2)) *
      (ENNReal.ofReal (exp (1/(4*T))) * windEnergy hn T f) := by
  have h : windToll T i j ≤ ENNReal.ofReal (exp (1/(4*T))) := by
    by_cases hij : i = j
    · rw [hij,windToll_same]
      exact ENNReal.one_le_ofReal.mpr (one_le_exp (by positivity))
    exact (windToll_pair _ hij).le
  have hh := add_le_add (wind_dominated hn ht i (windFee_meas hn hf))
    (wind_dominated hn ht j (windFee_meas hn hf))
  rw [← mul_add,← two_mul] at hh
  refine (mul_le_mul' (wind_scale_le hn ht) (mul_le_mul_left' (wind_bridge hn ht hs i j hf) _)).trans ?_
  rw [mul_left_comm (windScale hn T) 3,mul_left_comm (windScale hn T) (windMoment n),
    mul_left_comm (windScale hn T) (windToll T i j)]
  refine (mul_le_mul_left' (mul_le_mul_left' (mul_le_mul_left' (mul_le_mul' h hh) _) _) _).trans
    (le_of_eq ?_)
  unfold windEnergy
  ac_rfl

theorem angular_poincare (hn : 3 ≤ n) {T : ℝ} (ht : 0 < T) (hs : T/2 ≤ 1)
    (hv : speed n (T/2) ≤ 1) {f : Torus n → ℝ} (hf : WindSmooth f) :
    ENNReal.ofReal (T/2)^(2*n) * windOsc hn T f ≤
      windConstant n * ENNReal.ofReal (exp (1/(4*T))) * windEnergy hn T f := by
  have hm := windSmooth_meas hn hf
  have hg : Measurable (Function.uncurry (windDiff f)) :=
    (((hm.comp measurable_fst).sub (hm.comp measurable_snd)).pow_const (2:ℕ)).ennreal_ofReal
  refine (wind_tensor hn ht hs hv hg (fun i j => wind_two_cost hn ht hs i j hf)).trans
    (le_of_eq ?_)
  unfold windConstant
  simp only [mul_assoc]

end Roots
end MaxwellNetwork
