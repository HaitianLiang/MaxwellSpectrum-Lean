import ArcScale

/-! Charge all coordinates to the same posterior mark. No independence between the projected angles is needed. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


def arcConstant (n : ℕ) := (32*arcRate+1)/pulseSlope n + 2
def arcSpend (n : ℕ) (t s : ℝ) := arcConstant n*s^2/t^2
def arcBill (n : ℕ) (t s R S : ℝ) := arcSpend n t s * (R+(1/R)*(1+S)^2)

theorem arcConstant_ge (hn : 3 ≤ n) : 2 ≤ arcConstant n :=
  le_add_of_nonneg_left (by have := arcRate_pos; have := pulseSlope_pos hn; positivity)

theorem arcSpend_nn (hn : 3 ≤ n) (t s : ℝ) : 0 ≤ arcSpend n t s := by
  have hc : 0 < arcConstant n := by linarith [arcConstant_ge hn]
  unfold arcSpend; positivity

theorem arc_bill (hn : 3 ≤ n) {t R D L S : ℝ} (ht : 0 < t) (hu : t ≤ 1)
    (hr : 1 ≤ R) (hd : 0 < D) (hl : 0 ≤ L) (hs : pulseSlope n*t*D⁻¹+L ≤ S) (s : ℝ) :
    32*(arcRate*s^2*(1/R))*(1+L) ≤ arcBill n t s R S*D ∧
    s^2 ≤ arcBill n t s R S*t*D := by
  let a := pulseSlope n*t*D⁻¹
  let B := R+(1/R)*(1+S)^2
  have hp := pulseSlope_pos hn
  have hf := arcRate_pos
  have hr' : 0 < R := by linarith
  have ha : 0 ≤ a := by unfold a; positivity
  change a+L ≤ S at hs
  have hb : 0 ≤ B := by unfold B; positivity
  have h₁ : 1/R*(1+L)*a ≤ B := by
    have h := mul_le_mul (show 1+L ≤ 1+S by linarith)
      (show a ≤ 1+S by linarith) ha (by linarith)
    unfold B
    linarith only [hr',mul_le_mul_of_nonneg_left h (show 0 ≤ 1/R by positivity)]
  have h₂ : a ≤ B := by
    unfold B
    rw [one_div,inv_mul_eq_div,← sub_le_iff_le_add',le_div_iff₀ hr']
    nlinarith [sq_nonneg (R-(1+S)),mul_le_mul_of_nonneg_right hs hr'.le]
  have h₃ : arcConstant n*pulseSlope n = 32*arcRate+1+2*pulseSlope n := by
    rw [arcConstant,add_mul,div_mul_cancel₀ _ hp.ne']
  have hc : 0 < arcConstant n := by linarith [arcConstant_ge hn]
  have he : a*(arcBill n t s R S*t*D) = (32*arcRate+1+2*pulseSlope n)*s^2*B := by
    rw [← h₃]
    change a*(arcConstant n*s^2/t^2*B*t*D) = _
    unfold a
    field_simp
    ring
  have ha' : 0 < a := by unfold a; positivity
  constructor
  · apply le_of_mul_le_mul_left _ ha'
    have hx : 0 ≤ arcBill n t s R S := mul_nonneg (arcSpend_nn hn t s) hb
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hx hu) hd.le) ha)
    rw [he]
    calc
      _ = (32*arcRate*s^2)*(1/R*(1+L)*a) := by ring
      _ ≤ (32*arcRate*s^2)*B := mul_le_mul_of_nonneg_left h₁ (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)) hb
  apply le_of_mul_le_mul_left _ ha'
  rw [he]
  linarith only [mul_le_mul_of_nonneg_right h₂ (sq_nonneg s),
    show 0 ≤ arcRate*s^2*B by positivity,show 0 ≤ pulseSlope n*s^2*B by positivity]

theorem arc_fee (hn : 3 ≤ n) {t R a : ℝ} (ht : 0 < t) (hu : t ≤ 1)
    (hr : 1 ≤ R) (ha : a ≤ 2*R) (s : ℝ) :
    a*(s/√t)^2 ≤ arcSpend n t s*R := by
  rw [div_pow,sq_sqrt ht.le,arcSpend]
  have hh : 0 < R := by linarith
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_div_iff₀ ht (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right ha (show 0 ≤ t^2*s^2 by positivity),
    mul_le_mul_of_nonneg_right hu (show 0 ≤ R*t*s^2 by positivity),
    mul_le_mul_of_nonneg_right (arcConstant_ge hn) (show 0 ≤ R*t*s^2 by positivity)]

end Roots
end MaxwellNetwork
