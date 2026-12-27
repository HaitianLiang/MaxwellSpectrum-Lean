import PulseMoment

/-! An explicit global Gaussian minorant with constants independent of the angular lift. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity

theorem pulse_spatial {t : ℝ} (ht : 0 < t) {M : Sym} (hm : good M) (hd : M.a+M.d=1)
    {q : Point} {R : ℝ} (hq : ‖q‖ ≤ R) :
    ENNReal.ofReal (commonPeak t) * ENNReal.ofReal (exp (-((R/t)^2 * (t*M.det⁻¹)))) ≤
      Sew.spatial (2*t) M q.1 q.2 := by
  have hp := hm.2.2
  have hu := Real.sqrt_le_one.mpr (det_le hm hd)
  simp only [Prod.norm_def,Real.norm_eq_abs,max_le_iff] at hq
  have h₁ : π*(2*t)*√M.det ≤ 2*π*(2*t) := by
    nlinarith [mul_le_mul_of_nonneg_left hu (show 0 ≤ π*t by positivity),mul_pos pi_pos ht]
  unfold Sew.spatial commonPeak
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (by positivity) h₁))
    (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_))
  rw [le_div_iff₀ (by positivity : 0 < 2*t)]
  have h := (det_dual_upper hm hd q.1 q.2).trans (mul_le_mul_of_nonneg_right
    (add_le_add (sq_le_sq.mpr (hq.1.trans (le_abs_self _)))
      (sq_le_sq.mpr (hq.2.trans (le_abs_self _)))) (by positivity))
  rw [show -((R/t)^2 * (t*M.det⁻¹))*(2*t) = -(R^2+R^2)*M.det⁻¹ by field_simp; ring]
  linarith

def pulseCost (n : ℕ) (t : ℝ) (q : Space n) := (‖q‖/t)^2 * totalExpense n

theorem pulse_floor (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t) (hs : speed n t ≤ 1)
    (y d : Coord n) (q : Space n) :
    prefloor n t * ENNReal.ofReal (exp (-pulseCost n t q)) ≤ profile hn t y d q := by
  obtain ⟨hi,hb⟩ := expense_int hn ht hs y d
  let A := (‖q‖/t)^2
  have ha : 0 ≤ A := sq_nonneg _
  have hp : ∀ᵐ w ∂batch n, 0 ≤ A * expense hn t y d w :=
    (pinned_good hn ht y d).mono fun w hw => mul_nonneg ha
      (sum_nonneg fun i _ => mul_nonneg ht.le (inv_nonneg.mpr (hw i).2.2.le))
  have he : (∫ w, A * expense hn t y d w ∂batch n) ≤ pulseCost n t q := by
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hb ha
  refine le_trans (mul_le_mul_left' (negative_exp_mean (hi.const_mul A) hp he) (prefloor n t)) ?_
  rw [← lintegral_const_mul' _ _ (prefloor_finite n _).ne]
  apply lintegral_mono_ae
  filter_upwards [pinned_good hn ht y d] with w hw
  have h := prod_le_prod' (s := Finset.univ) (fun i _ =>
      pulse_spatial ht (hw i) (block_trace hn t y d w i) (norm_le_pi_norm q i))
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
    ← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (exp_pos _).le),← Real.exp_sum,
    sum_neg_distrib,← mul_sum] at h
  exact h

end Roots
end MaxwellNetwork
