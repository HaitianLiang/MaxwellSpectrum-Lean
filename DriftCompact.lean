import DriftArc

/-! A uniform estimate on every small spatial translation integrated over the actual angular marginal. The loss is below the spectral barrier. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


open Metric

def driftCost (f : Full n → ℝ) (r : ℝ) (d : Space n) (a : Torus n) :=
  ∫⁻ q in ball (0:Space n) r, ENNReal.ofReal ((f (a,q)-f (a,q+d))^2)

theorem driftCost_meas (hn : 3 ≤ n) {f : Full n → ℝ} (hf : testClass f) (r : ℝ) (d : Space n) :
    Measurable (driftCost f r d) :=
  ((((full_test_meas hn hf).sub ((full_test_meas hn hf).comp
    (measurable_fst.prodMk (measurable_snd.add_const d)))).pow_const (2:ℕ)).ennreal_ofReal).lintegral_prod_right'

theorem driftCost_lift (f : Full n → ℝ) (r : ℝ) (d : Space n) (y : Coord n) :
    driftCost f r d (project y) = driftPair f r (y,0) (y,d) := by
  simp [driftCost,driftPair,driftDelta,quotientPoint]

theorem driftCloud_bound (hn : 3 ≤ n) {f : Full n → ℝ} (hf : testClass f)
    {t c : ℝ} (ht : 0 < t) (hu : t ≤ 1) {b : Coord n} (hc : driftControl b c) (i : Fin n)
    {d : Space n} (hd : ‖d‖ ≤ 2*(c*t)) :
    windCloud t i (driftCost f (c*t) d) ≤
      2 * (driftBill n * (driftToll t * windCloud t i (windPatch t (driftFee hn f)))) := by
  let G (a x : Coord n) := driftWeight t a x * driftPrice hn f t (x+halfRay i) a
  have hm (a) : Measurable (G a) := (driftWeight_meas t a).mul
    ((driftPrice_meas hn hf t a).comp (measurable_id.add_const _))
  have h (x : Coord n) : radial t x * driftCost f (c*t) d (project (x+halfRay i)) ≤
      G b x + G (-b) x := by
    rw [driftCost_lift]
    have he (a) (ha : driftControl a c) (hx : x ∈ driftHalf a) :
        radial t x * driftPair f (c*t) (x+halfRay i,0) (x+halfRay i,d) ≤ G a x := by
      unfold G
      rw [driftWeight,Set.indicator_of_mem hx]
      exact mul_le_mul_left' (drift_route hn hf ht hu ha _ hd) _
    rcases drift_half_choice b x with hx|hx
    · exact (he b hc hx).trans le_self_add
    exact (he (-b) (drift_neg hc) hx).trans le_add_self
  refine (lintegral_mono (μ := angleLaw n t) h).trans ?_
  rw [lintegral_add_left (hm b),two_mul]
  exact add_le_add (driftHalf_cost hn hf ht hc i) (driftHalf_cost hn hf ht (drift_neg hc) i)

def driftConst (n : ℕ) := windPatchConst n * (2 * driftBill n)

theorem driftConst_finite (hn : 3 ≤ n) : driftConst n < ⊤ :=
  ENNReal.mul_lt_top (windPatchConst_finite hn)
    (ENNReal.mul_lt_top (by norm_num) (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top (by norm_num) (ENNReal.mul_lt_top (by norm_num)
        (by simp [driftDim]))) (by norm_num)))

theorem drift_compact (hn : 3 ≤ n) {T c : ℝ} (ht : 0 < T) (hu : T/2 ≤ 1)
    (hv : speed n (T/2) ≤ 1) {b : Coord n} (hc : driftControl b c)
    {f : Full n → ℝ} (hf : testClass f) {d : Space n} (hd : ‖d‖ ≤ 2*(c*(T/2))) :
    windObservable hn T (driftCost f (c*(T/2)) d) ≤
      driftConst n * (driftToll (T/2) * ENNReal.ofReal (physicalEnergy hn T f)) := by
  let t := T/2
  let C := prefloor n t * cushion n ^ 2
  let B := 2 * (driftBill n * (driftToll t * ENNReal.ofReal (physicalEnergy hn T f)))
  have h (i : Fin n) : C * (windScale hn T * windCloud t i (driftCost f (c*t) d)) ≤ B := by
    have h₁ := driftCloud_bound hn hf (half_pos ht) hu hc i hd
    have h₂ := wind_patch_one hn ht hv i (driftFee_meas hn hf)
    rw [driftFee_integral hn ht hf] at h₂
    refine (mul_le_mul_left' (mul_le_mul_left' h₁ (windScale hn T)) C).trans ?_
    rw [← mul_assoc,mul_left_comm _ 2,mul_left_comm (C * _) (driftBill n),
      mul_left_comm (C * _) (driftToll _),mul_assoc C]
    exact mul_le_mul_left' (mul_le_mul_left' (mul_le_mul_left' h₂ _) _) _
  have h₃ := mul_le_mul_left' (wind_dominates hn ht hu hv
    (driftCost_meas hn hf (c*t) d)) C
  rw [← mul_assoc C,mul_comm C (ENNReal.ofReal _ ^ n),
    show ENNReal.ofReal (T/2)^n * C = windFloor n from (windFloor_eq n ht).symm,
    mul_assoc (windLoss _),mul_left_comm C,mul_sum,mul_sum] at h₃
  have h₄ := sum_le_sum (s := Finset.univ) fun i _ => h i
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h₄
  have h₅ := mul_le_mul_left' (h₃.trans (mul_le_mul_left' h₄ _)) (windFloor n)⁻¹
  have hfin : windFloor n < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
  rw [← mul_assoc,ENNReal.inv_mul_cancel (windFloor_pos n).ne' hfin.ne,one_mul] at h₅
  refine h₅.trans (le_of_eq ?_)
  unfold B driftConst windPatchConst t
  simp only [mul_assoc]

end Roots
end MaxwellNetwork
