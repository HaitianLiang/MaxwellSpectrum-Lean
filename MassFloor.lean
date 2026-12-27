import MassSmallPlane

/-! Uniform two-sided-leg minorization on a spatial ball, with no angular regularity hypothesis. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


open Pair.Rotating Regularity

theorem negative_exp_mean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : Integrable f μ) (hp : ∀ᵐ w ∂μ, 0 ≤ f w) {C : ℝ} (hc : (∫ w, f w ∂μ) ≤ C) :
    ENNReal.ofReal (exp (-C)) ≤ ∫⁻ w, ENNReal.ofReal (exp (-f w)) ∂μ := by
  have he : Integrable (fun w => exp (-f w)) μ :=
    (integrable_const (1:ℝ)).mono' (continuous_exp.comp_aestronglyMeasurable hf.aestronglyMeasurable.neg)
      (hp.mono fun w hw => by rw [norm_of_nonneg (exp_pos _).le]; exact exp_le_one_iff.mpr (by linarith))
  rw [← ofReal_integral_eq_lintegral_ofReal he (ae_of_all _ fun w => (exp_pos _).le)]
  have h := integral_mono ((((integrable_const C).sub hf).add (integrable_const 1)).mul_const (exp (-C)))
    he (fun w => by
      change (C - f w + 1) * exp (-C) ≤ exp (-f w)
      refine (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (exp_pos _).le).trans ?_
      rw [← exp_add,show C - f w + -C = -f w by ring])
  rw [integral_mul_const,integral_add' ((integrable_const _).sub hf) (integrable_const _),
    integral_sub' (integrable_const _) hf,integral_const,integral_const,show μ.real Set.univ = 1 by simp,
    one_smul,one_smul] at h
  exact ENNReal.ofReal_le_ofReal ((le_mul_of_one_le_left (exp_pos _).le (by linarith)).trans h)

def cushion (n : ℕ) := ENNReal.ofReal (exp (-totalExpense n))

theorem profile_floor (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t) (hs : speed n t ≤ 1)
    (y d : Coord n) {q : Space n} (hq : ‖q‖ ≤ t) :
    prefloor n t * cushion n ≤ profile hn t y d q := by
  obtain ⟨hi,hb⟩ := expense_int hn ht hs y d
  have hp : ∀ᵐ w ∂batch n, 0 ≤ expense hn t y d w :=
    (pinned_good hn ht y d).mono fun w hw =>
      sum_nonneg fun i _ => mul_nonneg ht.le (inv_nonneg.mpr (hw i).2.2.le)
  refine le_trans (mul_le_mul_left' (negative_exp_mean hi hp hb) (prefloor n t)) ?_
  rw [← lintegral_const_mul' _ _ (prefloor_finite n _).ne]
  apply lintegral_mono_ae
  filter_upwards [pinned_good hn ht y d] with w hw
  have h := prod_le_prod' (s := Finset.univ) (fun i _ =>
      small_spatial ht (hw i) (block_trace hn t y d w i) ((norm_le_pi_norm q i).trans hq))
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
    ← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (exp_pos _).le),← Real.exp_sum,
    sum_neg_distrib] at h
  exact h

end Roots
end MaxwellNetwork
