import PulseRoute

/-! An angular penalty bounded independently of time for turns whose squared length is at most the half time. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity

def pulseToll (t : ℝ) := ENNReal.ofReal (exp (t/t))

theorem pulse_length {x b : Coord n} {t : ℝ} (hx : x ∈ driftHalf b) (hb : lengthSq b ≤ t)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    lengthSq (x+s • b) ≤ lengthSq x + t := by
  have he : lengthSq (x+s • b) = lengthSq x + 2*s*(∑ i, x i*b i)+s^2*lengthSq b := by
    unfold lengthSq
    rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hu := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*s by linarith [hs.1])
    (show ∑ i, x i*b i ≤ 0 from hx)
  have hh := mul_le_of_le_one_left (show 0 ≤ lengthSq b from sum_nonneg fun _ _ => sq_nonneg _)
    (show s^2 ≤ 1 from (sq_le_one_iff_abs_le_one _).mpr (by rw [abs_of_nonneg hs.1]; exact hs.2))
  linarith

theorem pulse_tilt {t : ℝ} (ht : 0 < t) {b : Coord n} (hb : lengthSq b ≤ t)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (y : Coord n) :
    radial t (y-s • b) * driftWeight t b (y-s • b) ≤
      pulseToll t * (radial t y * radial t y) := by
  by_cases h : y-s • b ∈ driftHalf b
  · have he := pulse_length h hb hs
    rw [sub_add_cancel] at he
    rw [driftWeight,Set.indicator_of_mem h,pulseToll,radial,radial,
      ← ENNReal.ofReal_mul (exp_pos _).le,← ENNReal.ofReal_mul (exp_pos _).le,
      ← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,← exp_add,← exp_add]
    apply ENNReal.ofReal_le_ofReal
    rw [exp_le_exp,← add_div,← add_div,show (t:ℝ)/t = (2*(t))/(2*t) by ring,← add_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  simp [driftWeight,Set.indicator_of_not_mem h]

theorem pulse_transport {t c : ℝ} (ht : 0 < t) {b : Coord n} (hc : driftControl b c) (hturn : lengthSq b ≤ t)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) {F : Coord n → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ x, driftWeight t b x * F (x+s • b) ∂angleLaw n t) ≤
      pulseToll t * ∫⁻ x, radial t x * F x ∂angleLaw n t := by
  let r := s • b
  have hr : ∑ i, r i = 0 := by simp [r,← mul_sum,hc.2.2.1]
  let g (x : Coord n) := driftWeight t b (x-r) * F x / radial t x
  have hg : Measurable g :=
    (((driftWeight_meas t b).comp (measurable_id.sub_const r)).mul hF).div (radial_meas t)
  have he (x) : radial t (x+r) * g (x+r) = driftWeight t b x * F (x+s • b) := by
    unfold g
    rw [ENNReal.mul_div_cancel (radial_pos _ _).ne' ENNReal.ofReal_ne_top,add_sub_cancel_right]
  simp_rw [← he]
  rw [angle_translate ht hr hg,← lintegral_const_mul _ ((radial_meas _).mul hF)]
  refine lintegral_mono fun x => ?_
  unfold g
  rw [← mul_div_assoc,← mul_assoc]
  refine le_trans (ENNReal.div_le_div_right (mul_le_mul_right'
    (pulse_tilt ht hturn hs x) _) _) (le_of_eq ?_)
  rw [mul_assoc,mul_assoc (radial t x),mul_div_assoc,mul_div_assoc,ENNReal.mul_div_cancel (radial_pos _ _).ne' ENNReal.ofReal_ne_top]

end Roots
end MaxwellNetwork
