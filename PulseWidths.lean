import PulseSteer

/-! A polynomial choice of all scales on every expanding ball. The small parameter a is allowed to be arbitrarily smaller than the half time. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


theorem pulseExpense_nn (hn : 3 ≤ n) : 0 ≤ totalExpense n := by
  have ha := rate_positive hn
  have hb : 0 ≤ inverseBound 1 1 :=
    add_nonneg (bound_pos zero_lt_one _ _).le (tsum_nonneg fun k => (seq_pos zero_lt_one 1 k).le)
  unfold totalExpense
  positivity

def pulseBound (n : ℕ) := 4*totalExpense n + (n:ℝ)*(2/pulseSlope n) + n*pulseConst + 1

theorem pulseBound_pos (hn : 3 ≤ n) : 0 < pulseBound n := by
  have h := pulseExpense_nn hn
  have hp := pulseSlope_pos hn
  have hh := pulseConst_pos
  unfold pulseBound
  positivity

theorem pulse_budget (hn : 3 ≤ n) {a t : ℝ} (ha : 0 < a) (ht : a ≤ t) (hu : a ≤ 1)
    (hb : pulseBound n * a ≤ 1) {q : Space n} (hq : ‖q‖ ≤ 2/a) :
    pulseBudget n t q + 1 ≤ 1/a^5 := by
  have hp := pulseSlope_pos hn
  have ht' := ha.trans_le ht
  have hx := pulseExpense_nn hn
  have hc := pulseConst_pos
  have hd : ‖q‖/t ≤ 2/a/a := by gcongr
  have hs : 2/(pulseSlope n*t) ≤ 2/(pulseSlope n*a) := by gcongr
  unfold pulseBudget pulseCost
  refine le_trans (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hd 2) hx)
      (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg n))) le_rfl) le_rfl) ?_
  rw [le_div_iff₀ (by positivity)]
  have he : ((2/a/a)^2 * totalExpense n + (n:ℝ)*(2/(pulseSlope n*a)) + n*pulseConst + 1)*a^5 =
      4*totalExpense n*a + (n:ℝ)*(2/pulseSlope n)*a^4 + n*pulseConst*a^5 + a^5 := by
    field_simp
    ring
  rw [he]
  have h₄ : a^4 ≤ a := pow_le_of_le_one ha.le hu (by norm_num)
  have h₅ : a^5 ≤ a := pow_le_of_le_one ha.le hu (by norm_num)
  unfold pulseBound at hb
  linarith only [hb,h₅,mul_le_mul_of_nonneg_left h₄ (show 0 ≤ (n:ℝ)*(2/pulseSlope n) by positivity),
    mul_le_mul_of_nonneg_left h₅ (show 0 ≤ (n:ℝ)*pulseConst by positivity)]

theorem pulse_widths (hn : 3 ≤ n) {a t : ℝ} (ha : 0 < a) (ht : a ≤ t) (hu : t ≤ 1)
    (hb : pulseBound n * a ≤ 1) (hs : 36*a ≤ pulseSlope n) :
    PulseWindow n t (2/a) (1/a^5) (a^15) := by
  have hp := pulseSlope_pos hn
  have ht' := ha.trans_le ht
  have h := ht.trans hu
  refine ⟨ht',(le_div_iff₀ ha).mpr (by linarith),by positivity,by positivity,?_,
    fun _ hq => pulse_budget hn ha ht h hb hq⟩
  have hl : 16*(2/a)^2*a^15+(1/a^5+1)*(2*t)*(2*a^15)
      ≤ 16*(2/a)^2*a^15+(1/a^5+1)*(2*1)*(2*a^15) := by gcongr
  have hr : 2*a*(pulseSlope n*a/(1/a^5)) ≤ 2*t*(pulseSlope n*t/(1/a^5)) := by gcongr
  refine hl.trans (le_trans ?_ hr)
  rw [show 16*(2/a)^2*a^15+(1/a^5+1)*(2*1)*(2*a^15) =
      (64*a^6+4*a^3+4*a^8)*a^7 by field_simp; ring,
    show 2*a*(pulseSlope n*a/(1/a^5))=2*pulseSlope n*a^7 by rw [one_div,div_inv_eq_mul]; ring]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith only [hs,show a^6 ≤ a from pow_le_of_le_one ha.le h (by norm_num),
    show a^3 ≤ a from pow_le_of_le_one ha.le h (by norm_num),
    show a^8 ≤ a from pow_le_of_le_one ha.le h (by norm_num)]

end Roots
end MaxwellNetwork
