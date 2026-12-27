import ArcFlat

/-! The centered radial factor and sector weights on the flat reference measure. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


def arcDensity (hn : 3 ≤ n) (t : ℝ) (e : Coord n) (x : Cover n) :=
  radial t (x.1-halfway e)^2 * pulsePair hn t e x.1 x.2

theorem arc_density_meas (hn : 3 ≤ n) (t : ℝ) (e : Coord n) :
    Measurable (arcDensity hn t e) :=
  (((radial_meas t).comp (measurable_fst.sub_const (halfway e))).pow_const 2).mul (pulsePair_meas hn _ _)

theorem arc_density_lt (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t) (e : Coord n) (x : Cover n) :
    arcDensity hn t e x ≠ ⊤ :=
  ENNReal.mul_ne_top (ENNReal.pow_lt_top (show radial t (x.1-halfway e) < ⊤ from ENNReal.ofReal_lt_top)).ne
    (ENNReal.mul_ne_top (profile_range hn ht 0 x.1 x.2).2.ne (profile_range hn ht x.1 (e-x.1) x.2).2.ne)

theorem arc_radial {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) (a : Coord n) (x : Cover n)
    (hn : 3 ≤ n) (s : ℝ) (u : Dir n) :
    let g (w : Cover n) := radial t (w.1-a)^2
    ArcRoot (g x) (g (runField x s u)) (g (runField x (-s) u))
      (s^2/t^6*pulseSize x.2) := by
  intro g
  have hr := pulseSize_ge hn x.2
  have he (p : Cover n) : (g p).toReal = exp (-lengthSq (p.1-a)/(2*t))^2 := by
    unfold g radial; rw [ENNReal.toReal_pow,ENNReal.toReal_ofReal (exp_pos _).le]
  unfold ArcRoot
  rw [he,he,he,sqrt_sq (exp_pos _).le,sqrt_sq (exp_pos _).le,← exp_add,sq (exp _),← exp_add]
  let K := s^2/t^6*pulseSize x.2
  refine (mul_le_mul_of_nonneg_right (show 1-K ≤ exp (-K) by linarith [add_one_le_exp (-K)])
    (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  have hk : s^2/t ≤ K := by
    exact (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (by simpa using pow_le_pow_of_le_one ht.le hu (by norm_num : 1 ≤ 6))).trans
        (le_mul_of_one_le_right (by positivity) hr)
  cases u with
  | inr i =>
    simp only [runField]
    linarith only [hk,show 0 ≤ s^2/t by positivity]
  | inl i =>
    have h : lengthSq (x.1+s • ray i-a)+lengthSq (x.1+(-s) • ray i-a) =
        2*lengthSq (x.1-a)+2*s^2*lengthSq (ray i) := by
      unfold lengthSq
      rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      ring
    rw [ray_length] at h
    have h₁ : 0 ≤ s^2*(1/(n:ℝ)) := by positivity
    simp only [runField]
    rw [div_le_iff₀ ht] at hk
    rw [← add_div,← add_div,le_div_iff₀ (by positivity),add_mul,div_mul_cancel₀ _ (by positivity)]
    linarith only [h,h₁,hk]

def arcPenalty (n : ℕ) (t : ℝ) := (1+2*arcCeiling n)/t^6

theorem arcPenalty_pos (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t) : 0 < arcPenalty n t := by
  have := arcCeiling_pos hn
  unfold arcPenalty; positivity

theorem arc_sector (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) (hs : speed n t ≤ 1)
    (e : Coord n) (x : Cover n) (s : ℝ) (u : Dir n) :
    ArcAff (arcDensity hn t e x) (arcDensity hn t e (runField x s u))
      (arcDensity hn t e (runField x (-s) u)) (arcPenalty n t*s^2*pulseSize x.2) := by
  have := arcCeiling_pos hn
  have := arcPenalty_pos hn ht
  have hr : 0 < pulseSize x.2 := by linarith [pulseSize_ge hn x.2]
  refine ArcRoot.aff ?_ (arc_density_lt hn ht _ _) (arc_density_lt hn ht _ _)
    (arc_density_lt hn ht _ _) (by positivity)
  rw [show arcPenalty n t*s^2*pulseSize x.2 =
    s^2/t^6*pulseSize x.2 + 2*arcCeiling n*s^2/t^6*pulseSize x.2 by unfold arcPenalty;ring]
  exact (arc_radial ht hu (halfway e) x hn s u).mul (arc_pair_profile hn ht hu hs e x s u)
    (by positivity) (by positivity)

end Roots
end MaxwellNetwork
