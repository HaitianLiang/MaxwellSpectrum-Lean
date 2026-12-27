import MassMultiplicity

/-! Radial contraction on every Gaussian component, then on the path mixture. Valid for all angular starts and increments. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


open Pair.Rotating

def pointSq (q : Point) := q.1^2 + q.2^2
def spatialSq (q : Space n) := ∑ i, pointSq (q i)
def tiltSpace (t a : ℝ) (q : Space n) := ENNReal.ofReal (exp ((1-a^2)*spatialSq q/(2*t)))

theorem spatial_sq_bound (hn : 3 ≤ n) (q : Space n) : ‖q‖^2 ≤ spatialSq q := by
  haveI : Nonempty (Fin n) := ⟨originIndex hn⟩
  obtain ⟨i,hi,hm⟩ := exists_max_image Finset.univ (fun j => ‖q j‖) univ_nonempty
  have h : ‖q‖ ≤ ‖q i‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    (fun j => hm j (Finset.mem_univ _))
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (le_trans ?_
    (single_le_sum (f := fun j => pointSq (q j)) (fun _ _ => by unfold pointSq; positivity) hi))
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  unfold pointSq
  rcases le_total |(q i).1| |(q i).2| with h|h
  · rw [max_eq_right h,sq_abs]; exact le_add_of_nonneg_left (sq_nonneg _)
  rw [max_eq_left h,sq_abs]; exact le_add_of_nonneg_right (sq_nonneg _)

theorem shrink_plane {M : Sym} (hm : good M) (tr : M.a+M.d=1)
    {t a : ℝ} (ht : 0 < t) (ha : a^2 ≤ 1) (q : Point) :
    ENNReal.ofReal (exp ((1-a^2)*pointSq q/(2*t))) * Sew.spatial (2*t) M q.1 q.2 ≤
      Sew.spatial (2*t) M (a*q.1) (a*q.2) := by
  have hh : quadratic (dual M) (a*q.1) (a*q.2) = a^2 * quadratic (dual M) q.1 q.2 := by
    unfold quadratic; ring
  rw [Sew.spatial,Sew.spatial,hh,mul_left_comm,← ENNReal.ofReal_mul (exp_pos _).le,
    ← exp_add,← add_div]
  refine mul_le_mul_left' (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr
    (div_le_div_of_nonneg_right ?_ (by positivity)))) _
  unfold pointSq
  linarith [mul_le_mul_of_nonneg_left (dual_lower hm tr q.1 q.2) (sub_nonneg.mpr ha)]

theorem shrink_profile (hn : 3 ≤ n) {t a : ℝ} (ht : 0 < t) (ha : a^2 ≤ 1)
    (y d : Coord n) (q : Space n) :
    tiltSpace t a q * profile hn t y d q ≤ profile hn t y d (a • q) := by
  rw [profile,← lintegral_const_mul' _ _ (show tiltSpace t a q ≠ ⊤ from ENNReal.ofReal_ne_top)]
  apply lintegral_mono_ae
  filter_upwards [pinned_good hn ht y d] with w hw
  have h := prod_le_prod' (s := Finset.univ) fun i _ =>
    shrink_plane (hw i) (block_trace hn t y d w i) ht ha (q i)
  rw [prod_mul_distrib,← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (exp_pos _).le),← exp_sum,
    ← Finset.sum_div,← Finset.mul_sum] at h
  exact h

theorem shrink_density (hn : 3 ≤ n) {t a : ℝ} (ht : 0 < t) (ha : a^2 ≤ 1)
    (y b : Coord n) (q : Space n) :
    tiltSpace t a q * density hn t (y,q) (b,0) ≤ density hn t (y,a • q) (b,0) := by
  simp only [density,refold,zero_sub,profile_even,← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun k => ?_
  rw [mul_left_comm,← mul_div_assoc]
  exact mul_le_mul_left' (ENNReal.div_le_div_right (shrink_profile hn ht ha y _ q) _) _

end Roots
end MaxwellNetwork
