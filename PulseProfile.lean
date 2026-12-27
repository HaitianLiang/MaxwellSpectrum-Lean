import PulseCompare

/-! Absorb the exceptional paths at each spatial position before integrating the endpoint law. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


theorem pulse_absorb {x y : ℝ≥0∞} (hx : x < ⊤)
    (h : x ≤ y + ENNReal.ofReal (exp (-1))*x) : x ≤ 2*y := by
  have he : 2 * ENNReal.ofReal (exp (-1)) ≤ 1 := by
    rw [← ENNReal.ofReal_ofNat (n := 2),← ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_le_one,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    linarith [add_one_le_exp (1:ℝ)]
  apply ENNReal.le_of_add_le_add_right hx.ne
  rw [← two_mul]
  refine (mul_le_mul_left' h 2).trans ?_
  rw [mul_add,← mul_assoc]
  exact add_le_add le_rfl (mul_le_of_le_one_left' he)

theorem pulse_profile (hn : 3 ≤ n) {t R K u : ℝ} (H : PulseWindow n t R K u)
    (hv : speed n t ≤ 1) {y d y' d' : Coord n} (hy : ‖y-y'‖ ≤ u/16) (hd : ‖d-d'‖ ≤ u/16)
    {q p : Space n} (hq : ‖q‖ ≤ R) (hp : ‖p‖ ≤ R) (he : ‖q-p‖ ≤ u) :
    profile hn t y d q ≤ 2 * pulseLoss n * profile hn t y' d' p := by
  rw [mul_assoc]
  apply pulse_absorb (profile_range hn H.time _ _ _).2
  have h := pulse_tail hn H.time hv y d q 1
  refine le_trans ?_ (add_le_add le_rfl h)
  have hm : Measurable (fun w => pinWeight hn t y' d' w p) :=
    weight_meas hn t y' measurable_const measurable_id measurable_const
  rw [profile,profile,← lintegral_const_mul _ hm,← lintegral_add_left (measurable_const.mul hm)]
  apply lintegral_mono_ae
  filter_upwards [pinned_good hn H.time y d,pinned_good hn H.time y' d'] with w h₁ h₂
  by_cases hw : w ∈ pulseGood hn t y d q (pulseBudget n t q+1)
  · exact le_trans (pulse_blocks hn H hy hd hq hp he h₁ h₂
      (le_trans (show pulseSum hn t y d w q ≤ _ from hw) (H.cost _ hq))) le_self_add
  simp only [Set.indicator_of_mem (mem_compl hw)]
  exact le_add_self

def pulsePair (hn : 3 ≤ n) (t : ℝ) (b y : Coord n) (q : Space n) :=
  profile hn t 0 y q * profile hn t y (b-y) q

def pulseFactor (n : ℕ) := (2*pulseLoss n)^2

theorem pulsePair_meas (hn : 3 ≤ n) (t : ℝ) (b : Coord n) :
    Measurable (Function.uncurry (pulsePair hn t b)) := by
  exact (profile_meas hn _ _ measurable_fst measurable_snd).mul
    (profile_joint hn _ measurable_fst (measurable_const.sub measurable_fst) measurable_snd)

theorem pulse_pair (hn : 3 ≤ n) {t R K u : ℝ} (H : PulseWindow n t R K u)
    (hv : speed n t ≤ 1) (b : Coord n) {y y' : Coord n} (hy : ‖y-y'‖ ≤ u/16)
    {q p : Space n} (hq : ‖q‖ ≤ R) (hp : ‖p‖ ≤ R) (he : ‖q-p‖ ≤ u) :
    pulsePair hn t b y q ≤ pulseFactor n * pulsePair hn t b y' p := by
  have h₁ := pulse_profile hn H hv (y := 0) (y' := 0) (by simp; linarith [H.width]) hy hq hp he
  have h₂ := pulse_profile hn H hv hy (d := b-y) (d' := b-y')
    (by rw [sub_sub_sub_cancel_left,norm_sub_rev]; exact hy) hq hp he
  rw [pulseFactor,sq,pulsePair,pulsePair,mul_mul_mul_comm (2*pulseLoss n)]
  exact mul_le_mul' h₁ h₂

end Roots
end MaxwellNetwork
