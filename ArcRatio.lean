import ArcPair

/-! Cancellation of the first order changes of a ratio. Here the two perturbed denominators are covariance determinants. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


theorem arc_close {d a e : ℝ} (hd : 0 ≤ d) (ha : 0 ≤ a)
    (hs : 16*e ≤ d) (h : (a-d)^2 ≤ e*(d+a)) :
    d ≤ 2*a ∧ a ≤ 2*d ∧ (a-d)^2 ≤ 3*e*d := by
  have h₁ := mul_le_mul_of_nonneg_right hs (add_nonneg hd ha)
  have h₂ : d ≤ 2*a := by
    by_contra! hx
    nlinarith [sq_nonneg (d-2*a)]
  have h₃ : a ≤ 2*d := by
    by_contra! hx
    nlinarith [sq_nonneg (a-2*d)]
  refine ⟨h₂,h₃,?_⟩
  rcases le_total 0 e with he|he
  · linarith only [h,mul_le_mul_of_nonneg_left h₃ he]
  have h₄ : e*(d+a) = 0 := le_antisymm (mul_nonpos_of_nonpos_of_nonneg he (by positivity))
    ((sq_nonneg _).trans h)
  nlinarith [mul_nonpos_of_nonpos_of_nonneg he ha]

theorem arc_ratio_side {d a L l e : ℝ} (hd : 0 < d) (ha : 0 < a) (hL : 0 ≤ L) (hl : 0 ≤ l)
    (he : 0 ≤ e) (hs : 16*e ≤ d) (h : (a-d)^2 ≤ e*(d+a))
    (hb : (a*l-d*L)^2 ≤ (e*L)*(d*L+a*l)) :
    d*l ≤ a*l - (a-d)*L + 12*e*L := by
  obtain ⟨ha',_,h₁⟩ := arc_close hd.le ha.le hs h
  have h₂ := (arc_close (mul_nonneg hd.le hL) (mul_nonneg ha.le hl)
    (show 16*(e*L) ≤ d*L by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hs hL) hb).2.2
  rcases hL.eq_or_lt with hz|hp
  · subst L
    simp only [mul_zero,zero_mul,sub_zero] at h₂
    have hx : a*l = 0 := by nlinarith
    rw [(mul_eq_zero.mp hx).resolve_left ha.ne']
    simp
  have h₃ : -(a-d)*(a*l-d*L) ≤ 3*e*d*L := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [h₂,mul_le_mul_of_nonneg_right h₁ (sq_nonneg L),
      sq_nonneg ((a-d)*L + (a*l-d*L))]
  apply le_of_mul_le_mul_left _ ha
  linarith only [h₃,mul_le_mul_of_nonneg_right h₁ hL,mul_le_mul_of_nonneg_right ha'
    (show 0 ≤ e*L by positivity)]

theorem arc_ratio {d a b L l r e : ℝ} (hd : 0 < d) (ha : 0 < a) (hb : 0 < b)
    (hL : 0 ≤ L) (hl : 0 ≤ l) (hr : 0 ≤ r) (he : 0 ≤ e) (hs : 16*e ≤ d)
    (h : ArcPair d a b e) (hp : ArcPair (d*L) (a*l) (b*r) (e*L)) :
    l+r-2*L ≤ 26*e*L/d := by
  rw [le_div_iff₀ hd]
  have h₁ := arc_ratio_side hd ha hL hl he hs h.left hp.left
  have h₂ := arc_ratio_side hd hb hL hr he hs h.right hp.right
  linarith only [h₁,h₂,hp.upper,mul_le_mul_of_nonneg_right h.lower hL]

end Roots
end MaxwellNetwork
