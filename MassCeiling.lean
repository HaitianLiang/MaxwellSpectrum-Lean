import MassFiber

/-! Uniform polynomial bound for the integrated two-leg density, with constants independent of the angular winding. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


open Pair.Rotating Regularity

def angularRate (n : ℕ) := (2*π*deviation n)^2

theorem rate_positive (hn : 3 ≤ n) : 0 < angularRate n := by
  have h := deviation_pos hn
  unfold angularRate
  positivity

theorem speed_linear {t : ℝ} (ht : 0 < t) :
    speed n t = angularRate n * t := by
  simp only [speed,angularRate,mul_pow,sq_sqrt ht.le]
  ring

def lossConst (n : ℕ) := (2:ℝ≥0∞)^n * ∑ _i : Fin n,
  ENNReal.ofReal (inverseBound 1 n) / ENNReal.ofReal (angularRate n/4)^n

theorem loss_finite (hn : 3 ≤ n) : lossConst n < ⊤ := by
  have hp := rate_positive hn
  unfold lossConst
  refine ENNReal.mul_lt_top (ENNReal.pow_lt_top (by norm_num)) (ENNReal.sum_lt_top.mpr fun _ _ => ?_)
  exact ENNReal.div_lt_top ENNReal.ofReal_lt_top.ne (pow_ne_zero _ (ENNReal.ofReal_pos.mpr
    (by positivity : 0 < angularRate n/4)).ne')

theorem control_scaled (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t) (hs : speed n t ≤ 1)
    (y d : Coord n) (i : Fin n) :
    ENNReal.ofReal t ^ n * (∫⁻ w, controlWeight hn t y d w i ∂batch n) ≤
      ENNReal.ofReal (inverseBound 1 n) / ENNReal.ofReal (angularRate n/4)^n := by
  let B := pinned (angularDriver hn i)
  let a := 2*π*y i
  let l := 2*π*d i
  have hp := rate_positive hn
  have hw := speed_pos hn ht
  have hj := scaled_moment B (pinned_law _) hw hs a l n
  have he := ofReal_integral_eq_lintegral_ofReal
    (inverse_integrable B (pinned_law _) hw a l n)
    (ae_of_all _ (inverse_nn B _ a l n))
  rw [ENNReal.le_div_iff_mul_le (Or.inl (pow_ne_zero _
    (ENNReal.ofReal_pos.mpr (by positivity : 0 < angularRate n/4)).ne'))
      (Or.inl (ENNReal.pow_lt_top ENNReal.ofReal_lt_top).ne)]
  have h := ENNReal.ofReal_le_ofReal hj
  rw [ENNReal.ofReal_mul (by positivity), he, ENNReal.ofReal_pow (by positivity),
    speed_linear ht,show angularRate n*t/4 = angularRate n/4*t by ring,
    ENNReal.ofReal_mul (by positivity),mul_pow] at h
  refine le_trans (le_of_eq ?_) h
  unfold controlWeight B a l
  rw [speed_linear ht]
  ac_rfl

theorem profile_scaled (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t) (hs : speed n t ≤ 1)
    (y d : Coord n) (q : Space n) :
    ENNReal.ofReal t ^ n * profile hn t y d q ≤
      ENNReal.ofReal (commonPeak t) ^ n * lossConst n := by
  have hm (i : Fin n) : Measurable (fun w => controlWeight hn t y d w i) :=
    (inverse_meas (pinned (angularDriver hn i)) _ _ _ n).ennreal_ofReal
  have h : profile hn t y d q ≤ ∫⁻ w, peak (2*t)^n * ∑ i, controlWeight hn t y d w i ∂batch n :=
    lintegral_mono_ae ((pinned_good hn ht y d).mono fun w hw => weight_bound hn ht y d w hw q)
  have hpeak : peak (2*t) = ENNReal.ofReal (commonPeak t) * 2 := by
    unfold peak commonPeak
    rw [← ENNReal.ofReal_ofNat (n := 2),← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
    ring
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun i _ => hm i),
    lintegral_finset_sum _ (fun i _ => hm i),hpeak,mul_pow] at h
  refine (mul_le_mul_left' h (ENNReal.ofReal t ^ n)).trans ?_
  rw [mul_left_comm,Finset.mul_sum,mul_assoc]
  exact mul_le_mul_left' (mul_le_mul_left'
    (sum_le_sum (fun i _ => control_scaled hn ht hs y d i)) _) _

theorem slice_upper (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t) (hs : speed n t ≤ 1)
    (y d : Coord n) : ENNReal.ofReal t ^ n * sliceWeight hn t y d ≤
      ENNReal.ofReal (commonPeak t) ^ n * lossConst n := by
  have hm := profile_meas hn t 0 (measurable_const (a := y)) (measurable_id (α := Space n))
  have he := profile_meas hn t y (measurable_const (a := d)) (measurable_id (α := Space n))
  simp only [id_eq] at hm he
  unfold sliceWeight
  rw [← lintegral_const_mul _ (hm.mul he)]
  refine le_trans (b := ∫⁻ q, (ENNReal.ofReal (commonPeak t) ^ n * lossConst n) * profile hn t y d q) (lintegral_mono (fun q => ?_)) (le_of_eq ?_)
  · rw [← mul_assoc]
    exact mul_le_mul_right' (profile_scaled hn ht hs 0 y q) (profile hn t y d q)
  rw [lintegral_const_mul _ he,profile_unit hn ht,mul_one]

end Roots
end MaxwellNetwork
