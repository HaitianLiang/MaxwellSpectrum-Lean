import WindBranch

/-! Uniform summability of the shortening estimate. The constant depends only on dimension. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


def windPrice (k : Shift n) :=
  ∏ l, ENNReal.ofReal (integerCost ((n:ℝ)^2) (k.val l))

theorem wind_summable (hn : 0 < n) :
    (∑' k : Shift n, windPrice k) ≤ integerBound ((n:ℝ)^2)^n := by
  let f := fun (_ : Fin n) (m : ℤ) => ENNReal.ofReal (integerCost ((n:ℝ)^2) m)
  refine (ENNReal.tsum_comp_le_tsum_of_injective (f := fun k : Shift n => k.val)
    Subtype.val_injective (fun z => ∏ i, f i (z i))).trans ?_
  rw [← lintegral_count,← count_product,lintegral_blocks _ f (fun _ => measurable_of_countable _)]
  have he (i) : ∑' m, f i m = integerBound ((n:ℝ)^2) := by
    rw [integerBound,ENNReal.ofReal_tsum_of_nonneg (fun m => show 0 ≤ integerCost ((n:ℝ)^2) m by
      unfold integerCost; positivity) (integerCost_sum (by positivity))]
  simp only [lintegral_count,he,prod_const,card_univ,Fintype.card_fin,le_refl]

theorem wind_payment (hn : 0 < n) {t d : ℝ} (ht : 0 < t) (hs : t ≤ 1)
    (k : Shift n) (hd : 0 ≤ d) (hk : ∀ l, |shift k l| ≤ (n:ℝ) * (d+1)) :
    ENNReal.ofReal (exp (-d/(2*t))) ≤ ENNReal.ofReal (exp 1) * windPrice k := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let u := -(d+1)/(2*(n:ℝ))
  have hl (l : Fin n) : ENNReal.ofReal (exp u) ≤
      ENNReal.ofReal (integerCost ((n:ℝ)^2) (k.val l)) := by
    refine ENNReal.ofReal_le_ofReal ?_
    unfold integerCost
    rw [← exp_add,Real.exp_le_exp]
    have h : |(k.val l:ℝ)| ≤ (n:ℝ)*(d+1) := hk l
    calc
      u = -((n:ℝ)*(d+1))/(2*(n:ℝ)^2) := by unfold u; field_simp; ring
      _ ≤ -|(k.val l:ℝ)|/(2*(n:ℝ)^2) :=
        div_le_div_of_nonneg_right (neg_le_neg h) (by positivity)
      _ ≤ _ := by
        rw [neg_div,neg_mul,one_div,← div_eq_inv_mul]
        linarith [show 0 ≤ 2/(2*(n:ℝ)^2) by positivity]
  refine le_trans ?_ (mul_le_mul_left' (prod_le_prod' (fun l (_ : l ∈ Finset.univ) => hl l)) _)
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (exp_pos _).le),← Real.exp_sum,
    ← ENNReal.ofReal_mul (exp_pos _).le,← Real.exp_add,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  rw [show (n:ℝ)*u = -(d+1)/2 by unfold u; field_simp; ring]
  have h := div_le_div_of_nonneg_left hd (show 0 < 2*t by positivity) (show 2*t ≤ 2 by linarith)
  rw [neg_div]
  linarith

def windFactor (n : ℕ) := (ENNReal.ofReal (exp 1) * integerBound ((n:ℝ)^2)^n) * 2

theorem windFactor_finite (n : ℕ) : windFactor n < ⊤ :=
  ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)) (by norm_num)

theorem wind_sum {t : ℝ} (ht : 0 < t) (hs : t ≤ 1) (i : Fin n)
    {f : Torus n → ℝ≥0∞} (hf : Measurable f) :
    (∑' k : Shift n, windIntegral t (ray i + shift k) f) ≤
      windFactor n * ∑ j, windIntegral t (ray j) f := by
  have hn : 0 < n := (Nat.zero_le _).trans_lt i.isLt
  let S := ∑ j, windIntegral t (ray j) f
  calc
    _ ≤ ∑' k : Shift n, ENNReal.ofReal (exp 1) * windPrice k * (2*S) := by
      refine ENNReal.tsum_le_tsum fun k => ?_
      obtain ⟨j,r,he,hr,hk⟩ := winding_max i k
      rw [he]
      exact (wind_reduce ht j r hf).trans (mul_le_mul' (wind_payment hn ht hs k hr hk)
        (mul_le_mul_left' (single_le_sum (f := fun l => windIntegral t (ray l) f) (fun _ _ => zero_le _) (mem_univ j)) _))
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_right,ENNReal.tsum_mul_left,windFactor,mul_assoc _ 2]
      exact mul_le_mul_right' (mul_le_mul_left' (wind_summable hn) _) _

end Roots
end MaxwellNetwork
