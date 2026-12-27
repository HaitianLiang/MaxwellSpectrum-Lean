import MassNormal

/-! Gaussian domination of winding sums outside angular sublevels. An arbitrarily small part of the action absorbs the two unbounded summations. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


theorem bump_volume {s : ℝ} (hs : 0 < s) :
    (∫⁻ x, bump s x) = ENNReal.ofReal (√(π*(2*s))) := by
  have h : (∫⁻ x, kernel1 (2*s) x) = 1 := by
    simpa using std_integral hs 0 (measurable_const (a := (1:ℝ≥0∞)))
  have he (x) : bump s x = ENNReal.ofReal (√(π*(2*s))) * kernel1 (2*s) x := by
    rw [kernel1,← ENNReal.ofReal_mul (by positivity),← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
    rfl
  simp_rw [he]
  rw [lintegral_const_mul _ (kernel1_measurable _),h,mul_one]

theorem radial_volume {s : ℝ} (hs : 0 < s) :
    (∫⁻ x : Coord n, radial s x) = ENNReal.ofReal (√(π*(2*s))) ^ n := by
  have hm (_i : Fin n) : Measurable (bump s) := by unfold bump; fun_prop
  simp_rw [radial_factor]
  rw [volume_pi,lintegral_blocks _ (fun _ : Fin n => bump s) hm]
  simp only [bump_volume hs,prod_const,card_univ,Fintype.card_fin]

theorem penalty_algebra {H a η X Z t : ℝ} (ht : 0 < t) (_he : 0 < η)
    (he' : η ≤ 1) (hs : t ≤ η) (hz : 0 ≤ Z)
    (ha : a = (1-η)*H) (hh : H ≤ t*X + Z) :
    -X/(2*1) + -Z/(2*t) ≤ -a/(2*t) + -X/(2*η⁻¹) + -Z/(2*1) := by
  have h := mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr he')
  have h' := mul_le_mul_of_nonneg_right hs hz
  rw [ha]
  have hf : -X/(2*η⁻¹) = -X * η/2 := by rw [div_eq_mul_inv, mul_inv_rev, inv_inv]; ring
  rw [hf]
  apply le_of_mul_le_mul_left _ (show 0 < 2*t by positivity)
  simp only [mul_add,mul_div_cancel₀ _ (show 2*t ≠ 0 by positivity)]
  linarith

def gaussianFactor (n : ℕ) := (ENNReal.ofReal (√(π*2))⁻¹)^n

theorem leg_penalty {t η H a : ℝ} (ht : 0 < t) (he : 0 < η) (he' : η ≤ 1)
    (hs : t ≤ η) (ha : a = (1-η)*H) (x z : Coord n)
    (hh : H ≤ lengthSq (offset t x) + lengthSq z) :
    stdWeight x * radial t z ≤ gaussianFactor n *
      (ENNReal.ofReal (exp (-a/(2*t))) * radial η⁻¹ x * radial 1 z) := by
  rw [stdWeight_formula,mul_assoc]
  apply mul_le_mul_left'
  unfold radial
  rw [← ENNReal.ofReal_mul (exp_pos _).le,← ENNReal.ofReal_mul (exp_pos _).le,
    ← ENNReal.ofReal_mul (mul_pos (exp_pos _) (exp_pos _)).le,
    ← exp_add,← exp_add,← exp_add]
  exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr
    (penalty_algebra ht he he' hs (sum_nonneg fun _ _ => sq_nonneg _) ha
      (hh.trans (add_le_add (offset_bound ht _) le_rfl))))

end Roots
end MaxwellNetwork
