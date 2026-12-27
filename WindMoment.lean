import WindDensity

/-! Finite velocity moment and exact independence of position and transverse Gaussian samples under the rotation. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


def windSpeed (x : Coord n) := ENNReal.ofReal ((2*(π/2)^2+2)*(1+lengthSq x))
def windMoment (n : ℕ) := ∫⁻ x, windSpeed x ∂windBase n

theorem windSpeed_meas : Measurable (windSpeed (n := n)) := by
  unfold windSpeed lengthSq
  fun_prop

theorem windMoment_finite (n : ℕ) : windMoment n < ⊤ := by
  let c := (2*(π/2)^2+2)*4
  have h (x : Coord n) : windWeight x * windSpeed x ≤
      gaussianFactor n * ENNReal.ofReal c * radial 2 x := by
    have hr : radial 1 (offset 1 x) ≤ 1 :=
      ENNReal.ofReal_le_one.mpr (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (sum_nonneg fun _ _ => sq_nonneg _)) (by norm_num)))
    refine le_trans (mul_le_mul_right' (mul_le_of_le_one_right' hr) _) ?_
    rw [stdWeight_formula,mul_assoc,mul_assoc]
    refine mul_le_mul_left' ?_ _
    rw [radial,windSpeed,radial,← ENNReal.ofReal_mul (exp_pos _).le,
      ← ENNReal.ofReal_mul (show 0 ≤ c by unfold c; positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h : 1+lengthSq x ≤ 4 * exp (lengthSq x/4) := by linarith [add_one_le_exp (lengthSq x/4)]
    calc
      _ ≤ exp (-lengthSq x/(2*1)) * ((2*(π/2)^2+2) * (4 * exp (lengthSq x/4))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity)
      _ = c * (exp (-lengthSq x/(2*1)) * exp (lengthSq x/4)) := by unfold c; ring
      _ = _ := by rw [← exp_add]; congr 2; ring
  rw [windMoment,windBase,lintegral_withDensity_eq_lintegral_mul _ windWeight_meas windSpeed_meas]
  refine (lintegral_mono h).trans_lt ?_
  rw [lintegral_const_mul _ (radial_meas _),radial_volume (by norm_num)]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
    ENNReal.ofReal_lt_top) (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)

abbrev windTwin (n : ℕ) := (windBase n).prod (windBase n)

theorem windTwin_pres {u : ℝ} (hu : 0 ≤ cos u) {G : WindPair n → ℝ≥0∞}
    (hg : Measurable G) :
    (∫⁻ p, G (windTurn u p) ∂windTwin n) = ∫⁻ p, G p ∂windTwin n := by
  have hh : Measurable (fun p => G (windTurn u p)) :=
    hg.comp (show Measurable (windTurn (n := n) u) by unfold windTurn; fun_prop)
  let W (p : WindPair n) := windWeight p.1 * windWeight p.2
  have hw : Measurable W := (windWeight_meas.comp measurable_fst).mul
    (windWeight_meas.comp measurable_snd)
  rw [windTwin,windBase,prod_withDensity windWeight_meas windWeight_meas,
    lintegral_withDensity_eq_lintegral_mul _ hw hh,
    lintegral_withDensity_eq_lintegral_mul _ hw hg]
  change _ = ∫⁻ p, (W * G) p ∂windVol n
  rw [← windTurn_pres hu (G := W * G) (hw.mul hg)]
  exact lintegral_congr fun p => by simp only [Pi.mul_apply,W,windTurn_weight]

theorem windTwin_split {u : ℝ} (hu : 0 ≤ cos u) {G : Coord n → ℝ≥0∞}
    (hg : Measurable G) :
    (∫⁻ p, windSpeed (windTurn u p).2 * G (windTurn u p).1 ∂windTwin n) =
    windMoment n * ∫⁻ x, G x ∂windBase n := by
  let F (p : WindPair n) := windSpeed p.2 * G p.1
  have hf : Measurable F := (windSpeed_meas.comp measurable_snd).mul (hg.comp measurable_fst)
  refine (windTwin_pres hu hf).trans ?_
  rw [windTwin,lintegral_prod _ hf.aemeasurable,windMoment,← lintegral_const_mul _ hg]
  exact lintegral_congr fun x => lintegral_mul_const (G x) (windSpeed_meas (n := n))

end Roots
end MaxwellNetwork
