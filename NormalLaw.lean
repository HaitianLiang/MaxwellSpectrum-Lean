import WindClassical

/-! Standard Gaussian rotation and translation in arbitrary covering dimension. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal RealInnerProductSpace
namespace MaxwellNetwork.Roots
open BridgeSpectrum
variable {n : ℕ}
namespace Angular
variable {d : ℕ}

def speedIntegral (n : ℕ) := ∫⁻ x, windSpeed x ∂vectorLaw n
theorem finite_speed (n : ℕ) : speedIntegral n < ⊤ := by
  let c := (2*(π/2)^2+2)*4
  have h (x : Coord n) : stdWeight x * windSpeed x ≤
      gaussianFactor n * ENNReal.ofReal c * radial 2 x := by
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
  rw [speedIntegral,vector_density,lintegral_withDensity_eq_lintegral_mul _ stdWeight_meas windSpeed_meas]
  refine (lintegral_mono h).trans_lt ?_
  rw [lintegral_const_mul _ (radial_meas _),radial_volume (by norm_num)]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
    ENNReal.ofReal_lt_top) (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)

abbrev twin (n : ℕ) := (vectorLaw n).prod (vectorLaw n)

theorem twin_pres {u : ℝ} (hu : 0 ≤ cos u) {G : WindPair n → ℝ≥0∞}
    (hg : Measurable G) :
    (∫⁻ p, G (windTurn u p) ∂twin n) = ∫⁻ p, G p ∂twin n := by
  have hh : Measurable (fun p => G (windTurn u p)) :=
    hg.comp (show Measurable (windTurn (n := n) u) by unfold windTurn; fun_prop)
  let W (p : WindPair n) := stdWeight p.1 * stdWeight p.2
  have hw : Measurable W := (stdWeight_meas.comp measurable_fst).mul
    (stdWeight_meas.comp measurable_snd)
  rw [twin,vector_density,prod_withDensity stdWeight_meas stdWeight_meas,
    lintegral_withDensity_eq_lintegral_mul _ hw hh,
    lintegral_withDensity_eq_lintegral_mul _ hw hg]
  change _ = ∫⁻ p, (W * G) p ∂windVol n
  rw [← windTurn_pres hu (G := W * G) (hw.mul hg)]
  exact lintegral_congr fun p => by simp only [Pi.mul_apply,W,stdWeight_formula,mul_mul_mul_comm (ENNReal.ofReal _ ^ n) (radial 1 _) (ENNReal.ofReal _ ^ n) (radial 1 _),windTurn_radial]

theorem twin_split {u : ℝ} (hu : 0 ≤ cos u) {G : Coord n → ℝ≥0∞}
    (hg : Measurable G) :
    (∫⁻ p, windSpeed (windTurn u p).2 * G (windTurn u p).1 ∂twin n) =
    speedIntegral n * ∫⁻ x, G x ∂vectorLaw n := by
  let F (p : WindPair n) := windSpeed p.2 * G p.1
  have hf : Measurable F := (windSpeed_meas.comp measurable_snd).mul (hg.comp measurable_fst)
  refine (twin_pres hu hf).trans ?_
  rw [twin,lintegral_prod _ hf.aemeasurable,speedIntegral,← lintegral_const_mul _ hg]
  exact lintegral_congr fun x => lintegral_mul_const (G x) (windSpeed_meas (n := n))


def segment (a b : Coord d) (s : ℝ) := a + s • (b-a)
theorem closest (y a b : Coord d) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    lengthSq (y-a) ≤ lengthSq (y-segment a b s) + lengthSq (b-a)/4 ∨
    lengthSq (y-b) ≤ lengthSq (y-segment a b s) + lengthSq (b-a)/4 := by
  have he : (1-s) * lengthSq (y-a) + s * lengthSq (y-b) =
      lengthSq (y-segment a b s) + s*(1-s) * lengthSq (b-a) := by
    unfold lengthSq
    rw [mul_sum,mul_sum,← sum_add_distrib,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun l _ => ?_
    simp only [Pi.sub_apply,segment,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hh : s*(1-s) * lengthSq (b-a) ≤ lengthSq (b-a)/4 := by
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (s-1/2)]) (sum_nonneg fun _ _ => sq_nonneg _)
  rcases le_total (lengthSq (y-a)) (lengthSq (y-b)) with h|h
  · left; nlinarith [mul_le_mul_of_nonneg_left h hs.1]
  right; nlinarith [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hs.2)]


theorem translated {g : Coord d → ℝ≥0∞} (hg : Measurable g) (c : Coord d) :
    (∫⁻ x, g (x+c) ∂vectorLaw d) = ∫⁻ y, stdWeight (y-c) * g y := by
  rw [vector_density,lintegral_withDensity_eq_lintegral_mul _ stdWeight_meas
    (show Measurable (fun x => g (x+c)) from hg.comp (measurable_id.add_const c)),← lintegral_add_right_eq_self (μ := volume)
      (fun y => stdWeight (y-c) * g y) c]
  simp

theorem translate_bound (a b : Coord d) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1)
    {g : Coord d → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ x, g (x+segment a b s) ∂vectorLaw d) ≤
      ENNReal.ofReal (exp (lengthSq (b-a)/8)) *
      ((∫⁻ x, g (x+a) ∂vectorLaw d) + ∫⁻ x, g (x+b) ∂vectorLaw d) := by
  have hm (c : Coord d) : Measurable (fun y => stdWeight (y-c)*g y) :=
    (stdWeight_meas.comp (measurable_id.sub_const c)).mul hg
  rw [translated hg,translated hg,translated hg,← lintegral_add_left (hm a),
    ← lintegral_const_mul _ ((hm a).add (hm b))]
  apply lintegral_mono
  intro y
  let c := segment a b s
  have hw (z : Coord d) (h : lengthSq (y-z) ≤ lengthSq (y-c) + lengthSq (b-a)/4) :
      stdWeight (y-c) * g y ≤ ENNReal.ofReal (exp (lengthSq (b-a)/8)) *
        (stdWeight (y-z) * g y) := by
    rw [← mul_assoc,stdWeight_formula,stdWeight_formula,mul_left_comm (ENNReal.ofReal _)]
    refine mul_le_mul_right' (mul_le_mul_left' ?_ _) _
    rw [radial,radial,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
    exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by linarith))
  rcases closest y a b hs with h|h
  · exact (hw a h).trans (mul_le_mul_left' le_self_add _)
  · exact (hw b h).trans (mul_le_mul_left' le_add_self _)

end Angular
end MaxwellNetwork.Roots
