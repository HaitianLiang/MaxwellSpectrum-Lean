import PulseWeakLimit

/-! Posterior second moments, including the mixed inverse-determinant and action term needed for short endpoint shifts. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


theorem pulse_exp_square {x B : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ B) :
    (1+x)^2 ≤ 2*(1+B)^2 + 8*(exp (-B)*exp x) := by
  rw [← exp_add]
  by_cases hh : x ≤ B
  · nlinarith [exp_pos (-B+x)]
  have h : -B+x = (-B+x)/2+(-B+x)/2 := by ring
  have h₁ := add_one_le_exp ((-B+x)/2)
  nth_rw 1 [h]
  rw [exp_add]
  nlinarith [sq_nonneg (1+B-(x-B)),sq_nonneg ((-B+x)/2+1),
    pow_le_pow_left₀ (show 0 ≤ (-B+x)/2+1 by linarith) h₁ 2]

def pulseQuadratic (n : ℕ) (t : ℝ) (q : Space n) :=
  2*(1+pulseBudget n t q)^2 + 8

theorem pulse_posterior_square (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t) (hs : speed n t ≤ 1)
    (y d : Coord n) (q : Space n) :
    (∫⁻ w, ENNReal.ofReal ((1 + pulseSum hn t y d w q)^2) * pinWeight hn t y d w q ∂batch n) ≤
      ENNReal.ofReal (pulseQuadratic n t q) * profile hn t y d q := by
  let B := pulseBudget n t q
  let W (w) := pinWeight hn t y d w q
  let F (w) := ENNReal.ofReal (exp (pulseSum hn t y d w q)) * W w
  have hm : Measurable W := weight_meas hn t y measurable_const measurable_id measurable_const
  have ha : 0 ≤ 2*(1+B)^2 := by positivity
  have hi : 0 ≤ 8*exp (-B) := by positivity
  refine le_trans (lintegral_mono_ae (g := fun w =>
    ENNReal.ofReal (2*(1+B)^2) * W w + ENNReal.ofReal (8*exp (-B))*F w) ?_) ?_
  · filter_upwards [pinned_good hn ht y d] with w hw
    have hx : 0 ≤ pulseSum hn t y d w q :=
      sum_nonneg fun i _ => pulseMark_nn hn ht (hw i) (block_trace hn t y d w i) _
    have hu := pulse_exp_square hx (pulseBudget_nn hn ht q)
    unfold F
    rw [← mul_assoc (ENNReal.ofReal (8*exp (-B))),← add_mul,← ENNReal.ofReal_mul hi,
      ← ENNReal.ofReal_add ha (by positivity)]
    rw [← mul_assoc 8] at hu
    exact mul_le_mul_right' (ENNReal.ofReal_le_ofReal hu) _
  rw [lintegral_add_left (measurable_const.mul hm),lintegral_const_mul _ hm,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (add_le_add le_rfl (mul_le_mul_left' (pulse_posterior hn ht hs y d q) _)).trans (le_of_eq ?_)
  change ENNReal.ofReal (2*(1+B)^2) * profile hn t y d q + ENNReal.ofReal (8*exp (-B)) *
    (ENNReal.ofReal (exp B)*profile hn t y d q) = _
  rw [← mul_assoc,← ENNReal.ofReal_mul hi,mul_assoc 8,← exp_add,neg_add_cancel,exp_zero,mul_one,
    ← add_mul,← ENNReal.ofReal_add ha (by norm_num)]
  rfl

end Roots
end MaxwellNetwork
