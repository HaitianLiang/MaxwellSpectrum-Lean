import WindResidual

/-! The full well projection defect splits into a spatial comparison error, an angular energy and exponentially small leakage. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


def windLocalA (n : ℕ) := (baseline n)⁻¹ * (2 * (windLoss n * (n * (2 * (3 * (windMoment n * 2)))) ))
def windLocalB (n : ℕ) := (baseline n)⁻¹ * (2 * (windLoss n * (n * (2 * (4 * (n:ℝ≥0∞))))))

theorem windLocalA_finite (hn : 3 ≤ n) : windLocalA n < ⊤ :=
  ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (baseline_pos n)) (ENNReal.mul_lt_top (by norm_num)
    (ENNReal.mul_lt_top (windLoss_finite hn) (ENNReal.mul_lt_top (by simp)
      (ENNReal.mul_lt_top (by norm_num) (ENNReal.mul_lt_top (by norm_num)
        (ENNReal.mul_lt_top (windMoment_finite n) (by norm_num)))))))

theorem windLocalB_finite (hn : 3 ≤ n) : windLocalB n < ⊤ :=
  ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (baseline_pos n)) (ENNReal.mul_lt_top (by norm_num)
    (ENNReal.mul_lt_top (windLoss_finite hn) (ENNReal.mul_lt_top (by simp)
      (ENNReal.mul_lt_top (by norm_num) (ENNReal.mul_lt_top (by norm_num) (by simp))))))

theorem wind_approx (hn : 3 ≤ n) {T r : ℝ} (ht : 0 < T) (hu : T/2 ≤ 1)
    (hv : speed n (T/2) ≤ 1) (hr : 0 < r) (hs : r ≤ 1/4) {f : Full n → ℝ}
    (hf : testClass f) {g : Torus n → ℝ} (hg : WindSmooth g) :
    windPower n T * windResidual hn T r f ≤
      windPower n T * (2 * windDistance hn T f g) +
      (windLocalA n * windEnergy hn T g + windLocalB n * (windLeak T r * windNorm hn T g)) := by
  let D := windPower n T * (2 * windDistance hn T f g)
  let S (x : Coord n) := ∑ i, windPenalty hn T r g i x
  have hm : Measurable S := Finset.measurable_sum _ fun i _ => windPenalty_meas hn T r hg i
  have h := lintegral_mono (μ := windBase n) (wind_sample_compare hn ht hu hv hr hs hf hg)
  change (∫⁻ _x, windPower n T * windResidual hn T r f ∂windBase n) ≤
    ∫⁻ x, D + 2 * (windLoss n * S x) ∂windBase n at h
  rw [lintegral_const,lintegral_add_left measurable_const,lintegral_const,windBase_total,
    lintegral_const_mul _ (measurable_const.mul hm),lintegral_const_mul _ hm] at h
  have h' := mul_le_mul_left' h (baseline n)⁻¹
  have hc (z : ℝ≥0∞) : (baseline n)⁻¹ * (z * baseline n) = z := by
    rw [mul_left_comm,ENNReal.inv_mul_cancel (baseline_pos n).ne' (baseline_finite n).ne,mul_one]
  rw [hc,mul_add,hc] at h'
  refine h'.trans (add_le_add le_rfl ?_)
  have hsum := sum_le_sum (s := Finset.univ) fun i _ => windPenalty_bound hn ht hu r hg i
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  unfold S
  rw [lintegral_finset_sum _ fun i _ => windPenalty_meas hn T r hg i]
  refine (mul_le_mul_left' (mul_le_mul_left' (mul_le_mul_left' hsum _) _) _).trans (le_of_eq ?_)
  unfold windLocalA windLocalB
  simp only [mul_add,mul_assoc]
  rw [mul_left_comm (windLeak T r) 4,mul_left_comm (windLeak T r) (n:ℝ≥0∞)]

end Roots
end MaxwellNetwork
