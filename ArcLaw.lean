import ArcTests

/-! Global horizontal comparison against the normalized Maxwell law. The argument does not differentiate a heat kernel. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


def arcRemainder (C s : ℝ) (a b : Full n → ℝ) (z : Full n) :=
  C*s^2*(pulseSize z.2*(a z^2+b z^2))

theorem arc_remainder_test {a b : Full n → ℝ} (ha : testClass a) (hb : testClass b) (C s : ℝ) :
    testClass (arcRemainder C s a b) :=
  arc_const_test _ (arc_size_test (arc_add_test (pulse_sq_test ha) (pulse_sq_test hb)))

set_option maxHeartbeats 600000 in
theorem arc_law (hn : 3 ≤ n) {T : ℝ} (ht : 0 < T) (hu : T/2 ≤ 1) (hs : speed n (T/2) ≤ 1)
    {a b : Full n → ℝ} (ha : testClass a) (hb : testClass b) (s : ℝ) (u : Dir n) :
    let G z := a (arcFlow hn (-s) u z)^2 + b (arcFlow hn s u z)^2 +
      arcRemainder (arcPenalty n (T/2)) s a b z
    0 ≤ ∫ z, G z.val - 2*(a z.val*b z.val) ∂maxwellMeasure hn T := by
  intro G
  let C := arcPenalty n (T/2)
  let g (z : Full n) := a (arcFlow hn (-s) u z)^2
  let h (z : Full n) := b (arcFlow hn s u z)^2
  let k := arcRemainder C s a b
  let f (z : Full n) := 2*|a z*b z|
  have hg : testClass g := pulse_sq_test (arc_flow_test hn ha _ _)
  have hh : testClass h := pulse_sq_test (arc_flow_test hn hb _ _)
  have hk : testClass k := arc_remainder_test ha hb _ _
  have hc : 0 < C := arcPenalty_pos hn (half_pos ht)
  have hf : Measurable f := measurable_const.mul ((full_test_meas hn ha).mul (full_test_meas hn hb)).abs
  have hp (z : Full n) : 0 ≤ pulseSize z.2 := zero_le_one.trans (pulseSize_ge hn _)
  have hn' (z) : 0 ≤ k z := by have := hp z; unfold k arcRemainder; positivity
  have hm (z) : 0 ≤ G z := add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (hn' _)
  have hl := arc_compare hn ht hf.ennreal_ofReal (full_test_meas hn hg).ennreal_ofReal
    (full_test_meas hn hh).ennreal_ofReal (full_test_meas hn hk).ennreal_ofReal s u (by
      intro e x
      have he (r : ℝ) : arcFlow hn (-r) u (quotientPoint (runField x r u)) = quotientPoint x := by
        rw [arc_flow_lift,arc_run_add,add_neg_cancel]
        cases u <;> simp [runField]
      have he' := he (-s)
      rw [neg_neg] at he'
      simp only [arcLift,f,g,h,he,he']
      simp only [mul_comm (arcDensity _ _ _ _)]
      refine (arc_sector hn (half_pos ht) hu hs e x s u (a (quotientPoint x)) (b (quotientPoint x))).trans ?_
      refine add_le_add le_rfl (mul_le_mul_right' (ENNReal.ofReal_le_ofReal ?_) _)
      let z := quotientPoint x
      have hr := hp z
      have hm : 2*|a z*b z| ≤ a z^2+b z^2 := by
        rw [abs_mul];nlinarith [sq_nonneg (|a z|-|b z|),sq_abs (a z),sq_abs (b z)]
      change 2*|a z*b z| * (C*s^2*pulseSize z.2) ≤ C*s^2*(pulseSize z.2*(a z^2+b z^2))
      exact (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ C*s^2*pulseSize z.2)).trans_eq (by ring))
  have hi := arc_test_int hn ht (arc_times_test hb ha.1)
  have hF : Integrable (fun z : State n => f z.val) (maxwellMeasure hn T) := hi.abs.const_mul 2
  have hG : Integrable (fun z : State n => G z.val) (maxwellMeasure hn T) :=
    arc_test_int hn ht (arc_add_test (arc_add_test hg hh) hk)
  have hr : (∫ z, f z.val ∂maxwellMeasure hn T) ≤ ∫ z, G z.val ∂maxwellMeasure hn T := by
    rw [← ENNReal.ofReal_le_ofReal_iff (show 0 ≤ ∫ z, G z.val ∂maxwellMeasure hn T from integral_nonneg fun z => hm z.val),
      ofReal_integral_eq_lintegral_ofReal hF (ae_of_all _ fun z => by unfold f; positivity),
      ofReal_integral_eq_lintegral_ofReal hG (ae_of_all _ fun z => hm z.val)]
    refine hl.trans (lintegral_mono fun z => le_of_eq ?_)
    dsimp
    rw [← ENNReal.ofReal_add (show 0 ≤ g z.val from sq_nonneg _) (show 0 ≤ h z.val from sq_nonneg _),
      ← ENNReal.ofReal_add (add_nonneg (show 0 ≤ g z.val from sq_nonneg _)
        (show 0 ≤ h z.val from sq_nonneg _)) (hn' _)]
  rw [integral_sub hG (hi.const_mul 2),sub_nonneg]
  exact (integral_mono (hi.const_mul 2) hF (fun _ => mul_le_mul_of_nonneg_left
    (le_abs_self _) (by norm_num : (0:ℝ) ≤ 2))).trans hr

end Roots
end MaxwellNetwork
