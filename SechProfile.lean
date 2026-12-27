import SliceLimit
import Gate

/-! The normalized reciprocal limiting density and its compact smooth truncations. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
namespace Trial
open Pair
open Sew Sew.Regularity
open scoped ENNReal

open scoped ContDiff
open Pair.Rotating

def rate (x : ℝ) := (cosh (π*x))⁻¹

theorem rate_pos (x : ℝ) : 0 < rate x := inv_pos.mpr (Real.cosh_pos _)

theorem rate_bound (x : ℝ) : rate x ≤ 1 :=
  inv_le_one_of_one_le₀ (Real.one_le_cosh _)

theorem rate_neg (x : ℝ) : rate (-x) = rate x := by rw [rate,mul_neg,cosh_neg]; rfl

theorem rate_smooth : ContDiff ℝ ∞ rate :=
  (show ContDiff ℝ ∞ (fun x : ℝ => cosh (π*x)) from (contDiff_const.mul contDiff_id).cosh).inv fun _ => (cosh_pos _).ne'

theorem rate_mass : (∫ x, rate x) = 1 := by
  have h := SharpGate.resistance (show (0:ℝ)<1/2 by norm_num)
    (show (0:ℝ)<1/2 by norm_num) pi_pos pi_pos
  have hf : SharpGate.conductance (1/2) (1/2) π π = 1 := by
    have hx : π/(π+π) = 1/2 := by field_simp; ring
    rw [SharpGate.conductance,hx,show π*(1/2) = π/2 by ring,sin_pi_div_two,
      show (π+π)/π=2 by field_simp; ring,mul_one,mul_assoc,
      ← Real.rpow_add (by norm_num : (0:ℝ)<1/2),show (1:ℝ)/2+1/2=1 by norm_num,Real.rpow_one]
    norm_num
  rw [hf,one_mul] at h
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)) h
  rw [rate,cosh_eq,SharpGate.weight]
  congr 1
  ring

theorem rate_int : Integrable rate := by
  by_contra h
  exact one_ne_zero (rate_mass.symm.trans (integral_undef h))

def slopeCut (n x : ℝ) :=
  smoothTransition (x+n)*smoothTransition (n-x)*rate x

theorem cut_smooth (n : ℝ) : ContDiff ℝ ∞ (slopeCut n) :=
  ((smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).mul
    (smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))).mul rate_smooth

theorem cut_bounds (n x : ℝ) : 0 ≤ slopeCut n x ∧ slopeCut n x ≤ rate x := by
  unfold slopeCut
  refine ⟨mul_nonneg (mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _))
    (rate_pos _).le, mul_le_of_le_one_left (rate_pos _).le ?_⟩
  exact mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _) (smoothTransition.le_one _)

theorem cut_int (n : ℝ) : Integrable (slopeCut n) := by
  refine rate_int.mono' (cut_smooth n).continuous.aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (cut_bounds _ _).1]
  exact (cut_bounds _ _).2

theorem cut_mass : Tendsto (fun n : ℝ => ∫ x, slopeCut n x) atTop (𝓝 1) := by
  rw [← rate_mass]
  refine tendsto_integral_filter_of_dominated_convergence rate
    (Eventually.of_forall fun n => (cut_smooth n).continuous.aestronglyMeasurable)
    (Eventually.of_forall fun n => Eventually.of_forall fun x => ?_)
    rate_int (Eventually.of_forall fun x => ?_)
  · rw [Real.norm_of_nonneg (cut_bounds _ _).1]; exact (cut_bounds _ _).2
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (1-x),eventually_ge_atTop (1+x)] with n ha hb
    rw [slopeCut,smoothTransition.one_of_one_le (by linarith : 1 ≤ x+n),
      smoothTransition.one_of_one_le (by linarith : 1 ≤ n-x),one_mul,one_mul]

structure Shape (C : ℝ) where
  N : ℝ
  pos : 0 < N
  f : ℝ → ℝ
  smooth : ContDiff ℝ ∞ f
  range : ∀ x, 0 ≤ f x ∧ f x ≤ 1
  left : ∀ x ≤ -N, f x = 0
  right : ∀ x ≥ N, f x = 1
  flat : ∀ x, N ≤ |x| → deriv f x = 0
  cap : ∀ x, prK * (deriv f x)^2 < C*(rate x)^2

theorem prK_pos : 0 < prK := by have := prD_pos; unfold prK; positivity

def primitive (n x : ℝ) := ∫ t in Iic x, slopeCut n t

theorem cut_deriv (n x : ℝ) : HasDerivAt (primitive n) (slopeCut n x) x := by
  have hc := (cut_smooth n).continuous
  have h := (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).add_const (primitive n 0)
  have he : primitive n = fun u => (∫ t in (0:ℝ)..u, slopeCut n t)+primitive n 0 := by
    funext u
    rw [← intervalIntegral.integral_Iic_sub_Iic (cut_int n).integrableOn (cut_int n).integrableOn]
    exact (sub_add_cancel _ _).symm
  rwa [he]

theorem cut_zero {n x : ℝ} (h : n ≤ |x|) : slopeCut n x = 0 := by
  rcases le_abs.mp h with h|h
  · rw [slopeCut,smoothTransition.zero_of_nonpos (by linarith : n-x ≤ 0),mul_zero,zero_mul]
  · rw [slopeCut,smoothTransition.zero_of_nonpos (by linarith : x+n ≤ 0),zero_mul,zero_mul]

theorem choose_shape {C : ℝ} (hc : prK < C) : Nonempty (Shape C) := by
  have hl := (tendsto_const_nhds (x := prK)).div (cut_mass.pow 2) (by norm_num)
  rw [one_pow,div_one] at hl
  obtain ⟨n,hn,hp,hs⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((cut_mass.eventually (lt_mem_nhds zero_lt_one)).and
      (hl.eventually (gt_mem_nhds hc)))).exists
  let m := ∫ x, slopeCut n x
  have hm : 0 < m := hp
  have hi : prK / m^2 < C := hs
  let f := fun x => primitive n x / m
  have hd (x : ℝ) : HasDerivAt f (slopeCut n x / m) x := (cut_deriv n x).div_const _
  have he : deriv f = fun x => slopeCut n x/m := funext fun x => (hd x).deriv
  refine ⟨n,hn,f,?_,?_,?_,?_,?_,?_⟩
  · rw [contDiff_infty_iff_deriv,he]
    exact ⟨fun x => (hd x).differentiableAt,(cut_smooth n).div_const _⟩
  · intro x
    refine ⟨div_nonneg (integral_nonneg fun y => (cut_bounds n y).1) hm.le,
      (div_le_one hm).mpr (setIntegral_le_integral (cut_int n)
        (Eventually.of_forall fun y => (cut_bounds n y).1))⟩
  · intro x hx
    have h : primitive n x = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => cut_zero ?_
      exact le_trans (by linarith [show y ≤ x from hy]) (neg_le_abs _)
    rw [show f x = primitive n x/m from rfl,h,zero_div]
  · intro x hx
    have h : primitive n x = m := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      exact cut_zero (hx.trans ((not_le.mp (show ¬ y ≤ x from hy)).le.trans (le_abs_self y)))
    rw [show f x = primitive n x/m from rfl,h,div_self hm.ne']
  · intro x hx
    rw [(hd x).deriv,cut_zero hx,zero_div]
  · intro x
    rw [he,div_pow,← mul_div_assoc,mul_div_right_comm]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (cut_bounds n x).1 (cut_bounds n x).2 _) (div_nonneg prK_pos.le (sq_nonneg _)))
      (mul_lt_mul_of_pos_right hi (sq_pos_of_pos (rate_pos x)))

end Trial
end Lift
end Vision
end BridgeSpectrum
