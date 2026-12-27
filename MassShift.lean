import MassFormula

/-! Exact angular completion of squares, including the normalization of a chosen lift. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


def halfway (b : Coord n) := (1/2:ℝ) • b

theorem halves (b : Coord n) : halfway b + halfway b = b := by
  unfold halfway
  rw [← add_smul,show (1/2:ℝ)+1/2=1 by norm_num,one_smul]

theorem len_mid (b x : Coord n) :
    lengthSq x + lengthSq (b - x) = lengthSq b / 2 + 2 * lengthSq (x-halfway b) := by
  unfold lengthSq
  rw [← sum_add_distrib,mul_sum,div_eq_mul_inv,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [Pi.sub_apply,halfway,Pi.smul_apply,smul_eq_mul]
  ring

theorem radial_mid {t : ℝ} (b x : Coord n) :
    radial t (x + halfway b) * radial t (b - (x + halfway b)) =
      radial (2*t) b * (radial t x * radial t x) := by
  have h := len_mid b (x+halfway b)
  rw [add_sub_cancel_right] at h
  unfold radial
  rw [← ENNReal.ofReal_mul (exp_pos _).le,← ENNReal.ofReal_mul (exp_pos _).le,
    ← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,← exp_add,← exp_add]
  congr 2
  rw [← add_div,← neg_add, h]
  ring

theorem completed_square {t : ℝ} (ht : 0 < t) {b : Coord n} (hb : ∑ i, b i = 0)
    {f : Coord n → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, radial t (b-x) * f x ∂angleLaw n t) =
      radial (2*t) b * ∫⁻ x, radial t x * f (x+halfway b) ∂angleLaw n t := by
  let r := halfway b
  have hr : ∑ i, r i = 0 := by simp [r,halfway,← mul_sum,hb]
  let g (x : Coord n) := radial t (b-x) * f x / radial t (x-r)
  have hg : Measurable g := (((radial_meas _).comp (measurable_const.sub measurable_id)).mul hf).div
    ((radial_meas _).comp (measurable_id.sub_const _))
  have hr' (x : Coord n) (u : ℝ≥0∞) : radial t x * (u/radial t x) = u :=
    ENNReal.mul_div_cancel (radial_pos _ _).ne' ENNReal.ofReal_ne_top
  have e := angle_translate ht hr hg
  have he (x) : radial t (x-r) * g x = radial t (b-x) * f x := hr' _ _
  simp_rw [he] at e
  have hf' : Measurable (fun x => radial t x * f (x+halfway b)) :=
    (radial_meas t).mul (hf.comp (measurable_id.add_const _))
  rw [← e,← lintegral_const_mul _ hf']
  apply lintegral_congr
  intro x
  change radial t (x+r) * (radial t (b-(x+r)) * f (x+r) / radial t (x+r-r)) = _
  rw [add_sub_cancel_right,div_eq_mul_inv,← mul_assoc,← mul_assoc]
  unfold r
  rw [radial_mid]
  calc
    _ = radial (2*t) b * (radial t x * (f (x+halfway b))) * (radial t x * (radial t x)⁻¹) := by ac_rfl
    _ = _ := by rw [ENNReal.mul_inv_cancel (radial_pos t x).ne' ENNReal.ofReal_ne_top,mul_one]

def baseline (n : ℕ) := ∫⁻ x, radial 1 x ∂angleLaw n 1

theorem baseline_pos (n : ℕ) : 0 < baseline n := by
  apply pos_iff_ne_zero.mpr
  intro h
  obtain ⟨x,hx⟩ := ((lintegral_eq_zero_iff (radial_meas _)).mp h).exists
  exact (radial_pos _ x).ne' hx

theorem baseline_eq {t : ℝ} (ht : 0 < t) :
    (∫⁻ x, radial t x ∂angleLaw n t) = baseline n := by
  rw [baseline,angleLaw,angleLaw,lintegral_map (radial_meas _) (offset_meas _),
    lintegral_map (radial_meas _) (offset_meas _)]
  apply lintegral_congr
  intro x
  rw [radial,radial,offset_length _ ht,offset_length _ one_pos]
  congr 2
  field_simp
  ring

end Roots
end MaxwellNetwork
