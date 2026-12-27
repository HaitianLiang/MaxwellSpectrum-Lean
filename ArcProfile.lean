import ArcAverage

/-! Two-sided shift estimate for the actual spatial density of a pinned leg, then for their product. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


theorem arc_bias {x y z : ℝ≥0∞} {a b K B : ℝ} (h : ArcWeight x y z K)
    (he : -(B-K) ≤ a+b) :
    ArcWeight x (arcExp a*y) (arcExp b*z) B := by
  unfold ArcWeight at *
  rw [mul_mul_mul_comm (arcExp a),← arcExp_add]
  refine le_trans ?_ (mul_le_mul_left' h _)
  rw [← mul_assoc,arcExp,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
  exact mul_le_mul_right' (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by linarith))) _

def arcLeg (hn : 3 ≤ n) (t : ℝ) (b : Bool) (e : Coord n) (x : Cover n) :=
  profile hn t (arcStart b x.1) (arcJump b e x.1) x.2

theorem arc_profile (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) (hs : speed n t ≤ 1)
    (b : Bool) (e : Coord n) (x : Cover n) (s : ℝ) (u : Dir n) :
    ArcRoot (arcLeg hn t b e x) (arcLeg hn t b e (runField x s u)) (arcLeg hn t b e (runField x (-s) u))
      (arcCeiling n*s^2/t^6*pulseSize x.2) := by
  obtain ⟨A,ha,h⟩ := arc_couple hn ht hu b e x s u
  let F (p : Cover n) (w : Drivers n) := pinWeight hn t (arcStart b p.1) (arcJump b e p.1) w p.2

  let H (r : ℝ) (w : Drivers n) := arcExp (A.bias (r/√t) w) * F (runField x r u) (A.step (r/√t) w)
  have hm (p) : Measurable (F p) := weight_meas hn t _ measurable_const measurable_id measurable_const
  have hi (r) : Measurable (H r) := (A.weight _).mul ((hm _).comp (A.step_meas _))
  have hf (p w) : F p w ≠ ⊤ := (ENNReal.prod_lt_top (s := Finset.univ)
    (fun i _ => lt_top_iff_ne_top.mpr (spatial_finite (2*t) (arcMatrix hn t b e p.1 w i) (p.2 i)))).ne
  have hh (r w) : H r w ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hf _ _)
  have hr := pulseSize_ge hn x.2
  have hr' : 0 < pulseSize x.2 := by linarith
  have hw : ∀ᵐ w ∂batch n, ArcAff (F x w) (H s w) (H (-s) w)
      (arcCost n t s (pulseSize x.2) (arcTotal hn t b e x w)) := by
    filter_upwards [h] with w hw
    refine arc_weight_aff (hf _ _) (hh _ _) (hh _ _) (arcCost_nn hn t s hr _) ?_
    let K := arcBill n t s (pulseSize x.2) (arcTotal hn t b e x w)
    have hg := arcSpend_nn hn t s
    have hk : 0 ≤ K := by unfold K arcBill; positivity
    intro h₁
    change (n:ℝ)*K+arcSpend n t s*pulseSize x.2 ≤ 1 at h₁
    have hs' : K ≤ 1 := by
      have hn' : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      linarith only [h₁,mul_le_mul_of_nonneg_right hn' hk,mul_nonneg hg hr'.le]
    unfold H
    rw [neg_div]
    refine arc_bias (arc_weight_prod (hw hs')) ?_
    rw [A.pair,arcCost]
    linarith only [arc_fee hn ht hu hr ha s]
  have hb := arc_average (hi s) (hi (-s)) hw (arc_posterior hn ht hu hs s (arcStart b x.1)
    (arcJump b e x.1) x.2)
  have he (r) : (∫⁻ w, H r w ∂batch n) = arcLeg hn t b e (runField x r u) :=
    A.change (r/√t) _ (hm _)
  rw [he,he] at hb
  have hy (p : Cover n) : 0 < arcLeg hn t b e p ∧ arcLeg hn t b e p < ⊤ :=
    profile_range hn ht _ _ _
  have := arcCeiling_pos hn
  exact hb.root (hy _).2.ne (hy _).2.ne (hy _).2.ne (hy _).1 (hy _).1 (by positivity)

theorem arc_pair_profile (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) (hs : speed n t ≤ 1)
    (e : Coord n) (x : Cover n) (s : ℝ) (u : Dir n) :
    let p (w : Cover n) := pulsePair hn t e w.1 w.2
    ArcRoot (p x) (p (runField x s u)) (p (runField x (-s) u))
      (2*arcCeiling n*s^2/t^6*pulseSize x.2) := by
  have := arcCeiling_pos hn
  have hr : 0 < pulseSize x.2 := by linarith [pulseSize_ge hn x.2]
  have H := (arc_profile hn ht hu hs true e x s u).mul
    (arc_profile hn ht hu hs false e x s u) (by positivity) (by positivity)
  rw [← two_mul,← mul_assoc,← mul_div_assoc,← mul_assoc] at H
  exact H

end Roots
end MaxwellNetwork
