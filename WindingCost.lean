import EndpointMoment
import Mathlib.Analysis.Normed.Group.Tannery

/-! Exponential control of nonprincipal windings and exact weights of the two principal ones. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
open Pair.Rotating

def cost (T d : ℝ) (j : ℤ) := (d^2 - (winding d j)^2)/(2*T)

theorem cost_zero (T d : ℝ) : cost T d 0 = 0 := by simp [cost,winding]

theorem cost_neg {T : ℝ} (ht : 0 < T) (r : ℝ) : cost T (π/2-T*r) (-1) = -π*r := by
  simp only [cost,winding,Int.cast_neg,Int.cast_one]
  field_simp; ring

theorem drift_gap {d : ℝ} (ha : |d-π/2| ≤ 1/16) {j : ℤ} (hj : j ≠ 0) (hk : j ≠ -1) :
    2*|(j:ℝ)| ≤ (winding d j)^2 - d^2 := by
  rw [abs_le] at ha
  unfold winding
  rcases lt_or_gt_of_ne hj with hp|hp
  · have h : (j:ℝ) ≤ -2 := by exact_mod_cast (show j ≤ -2 by omega)
    rw [abs_of_neg (by linarith : (j:ℝ) < 0)]
    have he : 2*d + j*π ≤ -2 := by linarith [mul_le_mul_of_nonneg_right h pi_pos.le,pi_gt_three]
    have hz := mul_le_mul_of_nonpos_left he
      (mul_nonpos_of_nonpos_of_nonneg (by linarith : (j:ℝ) ≤ 0) pi_pos.le)
    linarith only [hz,mul_le_mul_of_nonpos_left pi_gt_three.le (by linarith : (j:ℝ) ≤ 0),h]
  · have h : (0:ℝ) < j := by exact_mod_cast hp
    rw [abs_of_pos h]
    have he : 2 ≤ 2*d + j*π := by linarith [mul_pos h pi_pos,pi_gt_three]
    have hz := mul_le_mul_of_nonneg_left he (mul_pos h pi_pos).le
    linarith only [hz,mul_le_mul_of_nonneg_left pi_gt_three.le h.le,h]

theorem cost_tail {T d : ℝ} (ht : 0 < T) (ha : |d-π/2| ≤ 1/16) {j : ℤ}
    (hj : j ≠ 0) (hk : j ≠ -1) :
    cost T d j ≤ -|(j:ℝ)|/T := by
  rw [cost,div_le_div_iff₀ (by positivity) ht]
  linarith only [mul_le_mul_of_nonneg_right (drift_gap ha hj hk) ht.le]

theorem cost_major {T r R : ℝ} (ht : 0 < T) (ht' : T ≤ 1)
    (ha : |π/2-T*r-π/2| ≤ 1/16) (hR : 0 ≤ R) (hr : -π*r + 1 ≤ R) (j : ℤ) :
    cost T (π/2-T*r) j ≤ R + -|(j:ℝ)| := by
  by_cases hj : j = 0
  · subst j; simpa [cost_zero] using hR
  by_cases hk : j = -1
  · subst j
    rw [cost_neg ht]; norm_num; linarith
  have h := cost_tail ht ha hj hk
  refine h.trans (le_trans ?_ (le_add_of_nonneg_left hR))
  rw [div_le_iff₀ ht]
  exact le_mul_of_le_one_right (neg_nonpos.mpr (abs_nonneg _)) ht'

variable {ι : Type*} {l : Filter ι} {T d : ι → ℝ}

theorem close_angle (hd : Tendsto d l (𝓝 (π/2))) : ∀ᶠ i in l, |d i-π/2| ≤ 1/16 :=
  (((hd.sub_const (π/2)).abs).eventually (gt_mem_nhds
    (by norm_num : |π/2-π/2| < 1/16))).mono fun _ h => le_of_lt h

theorem cost_decay (ht : Tendsto T l (𝓝[>] 0)) (hd : Tendsto d l (𝓝 (π/2)))
    {j : ℤ} (hj : j ≠ 0) (hk : j ≠ -1) :
    Tendsto (fun i => exp (cost (T i) (d i) j)) l (𝓝 0) := by
  apply Real.tendsto_exp_atBot.comp
  have h : (j:ℝ) ≠ 0 := by exact_mod_cast hj
  have hz : Tendsto (fun i => -|(j:ℝ)| / T i) l atBot := by
    simp_rw [div_eq_mul_inv]
    exact (tendsto_inv_nhdsGT_zero.comp ht).const_mul_atTop_of_neg
      (neg_neg_of_pos (abs_pos.mpr h))
  refine tendsto_atBot_mono' l ?_ hz
  filter_upwards [(tendsto_nhdsWithin_iff.mp ht).2,close_angle hd] with i hi ha
  exact cost_tail hi ha hj hk

theorem weighted_sum (k : ℕ) :
    Summable (fun j : ℤ => |(j:ℝ)|^k * exp (-|(j:ℝ)|)) := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa using Real.summable_pow_mul_exp_neg_nat_mul k zero_lt_one

end Lift
end Vision
end BridgeSpectrum

