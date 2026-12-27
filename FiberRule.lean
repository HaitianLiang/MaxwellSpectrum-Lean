import WideRate

/-! A lower profile on one angular line gives both the sharp inverse resistance and exponentially large window masses. -/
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

open Pair.Rotating

def slack := π^2/128

theorem slack_pos : 0 < slack := by unfold slack; positivity
theorem slack_small : slack < π^2/8 := by unfold slack; linarith [sq_pos_of_pos pi_pos]

variable {K : Kernel Pose} (p : Parameters K) (hK : SmoothKernel K)
    {q : Point} {γ η a b d l r : ℝ}

def intensity := massUnit p.T * denom p * (p.T*√p.T)

theorem intensity_pos : 0 < intensity p := by
  have := p.time
  have h₀ := unit_pos p.time
  have h₁ := denom_pos p
  unfold intensity; positivity

def lineProfile (q : Point) (γ η d a b : ℝ) : Prop :=
  ∀ x ∈ Icc a b, (1+8*η)*γ ≤ wide η ((d-x)/p.T) *
    (intensity p * p.density (pose q x))

include hK in
theorem profile_resistance (he : 0 < η) (hab : a < b)
    (h : lineProfile p q γ η d a b) :
    γ ≤ intensity p * p.T * (resistance p q a b)⁻¹ := by
  have hp := intensity_pos p
  have hm : 0 < 1+8*η := by positivity
  let G := fun x => (p.density (pose q x))⁻¹
  let F := fun x => wide η ((d-x)/p.T)
  have hc : Continuous G := ((p.weight hK).C1.continuous.comp (pose_cont q)).inv₀
    (fun _ => (p.density_pos _).ne')
  have hf : Continuous F := (wide_cont η).comp
    ((continuous_const.sub continuous_id).div_const _)
  have hh : (∫ x in a..b, ((1+8*η)*γ)*G x) ≤ ∫ x in a..b, intensity p * F x := by
    refine intervalIntegral.integral_mono_on hab.le
      ((continuous_const.mul hc).intervalIntegrable _ _)
      ((continuous_const.mul hf).intervalIntegrable _ _) ?_
    intro x hx
    unfold G F
    rw [← div_eq_mul_inv,div_le_iff₀ (p.density_pos _)]
    exact (h x hx).trans (le_of_eq (by ring))
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hh
  have hi := hh.trans (mul_le_mul_of_nonneg_left (wide_area he p.time hab.le d) hp.le)
  rw [← div_eq_mul_inv,le_div_iff₀ (resistance_pos p hK q hab)]
  apply le_of_mul_le_mul_left _ hm
  change (1+8*η)*γ*resistance p q a b ≤ _ at hi
  linarith only [hi]

theorem profile_away (he : 0 < η) (hg : 0 ≤ γ)
    (h : lineProfile p q γ η d a b) {x : ℝ} (hx : x ∈ Icc a b) (hd : π/8 ≤ |d-x|) :
    exp (2*slack/p.T)*γ ≤ 2*(intensity p * p.density (pose q x)) := by
  have ht := p.time
  let v := (d-x)/p.T
  have hm : 2*slack/p.T ≤ π*|v|/8 := by
    unfold v slack
    rw [abs_div,abs_of_pos ht,← mul_div_assoc π,div_right_comm _ p.T,div_le_div_iff_of_pos_right ht]
    linarith only [mul_le_mul_of_nonneg_left hd pi_pos.le]
  have hf := mul_le_mul_of_nonneg_right (exp_le_exp.mpr hm) hg
  have hn := mul_le_mul_of_nonneg_left (h x hx) (exp_pos (π*|v|/8)).le
  have hk := mul_le_mul_of_nonneg_right (wide_range he v).2
    (mul_pos (intensity_pos p) (p.density_pos (pose q x))).le
  change exp (π*|v|/8) * ((1+8*η)*γ) ≤ exp (π*|v|/8) * (wide η v * _) at hn
  refine hf.trans ?_
  apply le_of_mul_le_mul_left _ (show 0 < 1+η by positivity)
  linarith only [hn,hk,mul_nonneg he.le (mul_nonneg (exp_pos (π*|v|/8)).le hg)]

include hK in
theorem profile_window (he : 0 < η) (hg : 0 ≤ γ)
    (h : lineProfile p q γ η d a b) {δ : ℝ} (hδ : 0 < δ)
    (hu : 16/δ^2 ≤ exp (slack/p.T)*p.T)
    (hw : 1/4 ≤ r-l) (n : ℤ)
    (hs : ∀ x ∈ Icc l r, x+n*π ∈ Icc a b ∧ π/8 ≤ |d-(x+n*π)|) :
    γ ≤ intensity p * p.T * (allowance p δ slack * slabMass p l r q) := by
  have ht := p.time
  let E := exp (slack/p.T)
  have hE : 0 < E := exp_pos _
  have hf : (∫ _x in Icc l r, exp (2*slack/p.T)*γ) ≤
      ∫ x in Icc l r, (2*intensity p) * p.density (pose q x) := by
    have hc := (p.weight hK).C1.continuous.comp (pose_cont q)
    refine setIntegral_mono_on (integrableOn_const.mpr (Or.inr isCompact_Icc.measure_lt_top))
      ((continuous_const.mul hc).integrableOn_Icc) measurableSet_Icc ?_
    intro x hx
    have hp : Function.Periodic (fun z => p.density (pose q z)) π :=
      fun y => (p.weight hK).period (pose q y)
    have hh : p.density (pose q (x+n*π)) = p.density (pose q x) := by
      simpa only [zsmul_eq_mul] using hp.zsmul n x
    have hl := profile_away p he hg h (hs x hx).1 (hs x hx).2
    rw [hh,← mul_assoc] at hl
    exact hl
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Icc_of_le (by linarith : l ≤ r),
    integral_const_mul,show 2*slack/p.T = slack/p.T+slack/p.T by ring,exp_add] at hf
  have hq : E*(E*γ) ≤ 8*intensity p * slabMass p l r q := by
    have hb := mul_le_mul_of_nonneg_right hw (mul_nonneg (mul_pos hE hE).le hg)
    unfold E at hb ⊢
    unfold slabMass
    linarith only [hb,hf]
  have hd : 16 ≤ E*p.T*δ^2 := (div_le_iff₀ (by positivity : 0 < δ^2)).mp hu
  have ha := mul_le_mul_of_nonneg_right hd (mul_nonneg hE.le hg)
  have hb := mul_le_mul_of_nonneg_left hq (show 0 ≤ p.T*δ^2 by positivity)
  change γ ≤ intensity p * p.T * (δ^2/(2*E) * slabMass p l r q)
  rw [div_mul_eq_mul_div,← mul_div_assoc,le_div_iff₀ (by positivity : 0 < 2*E)]
  linarith only [ha,hb]

end Trial
end Lift
end Vision
end BridgeSpectrum
