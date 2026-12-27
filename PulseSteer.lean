import PulseRadial

/-! The short turn may be chosen with steering constant proportional to the width, simultaneously in every plane. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


theorem pulse_steering (hn : 3 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, 0 < u → u ≤ 1/2 →
      ∃ b : Coord n, driftControl b (C*u) ∧ ‖b‖ ≤ u/16 ∧ lengthSq b ≤ u := by
  let j := originIndex hn
  obtain ⟨k,_,hk⟩ := exists_min_image Finset.univ (fun i => |ray j i|) ⟨j,mem_univ _⟩
  have hp : 0 < |ray j k| := abs_pos.mpr (ray_regular hn j k).2
  refine ⟨|ray j k|/64,by positivity,?_⟩
  intro u hu hv
  let b := (u/16) • ray j
  have hb (i) : |b i| ≤ u/16 := by
    simp only [b,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (show 0 < u/16 by positivity)]
    exact mul_le_of_le_one_right (by positivity) (ray_regular hn j i).1.le
  refine ⟨b,⟨by positivity,?_,?_,?_,fun i => (hb i).trans (by linarith),?_⟩,?_⟩
  · nlinarith [(ray_regular hn j k).1]
  · simp [b,← mul_sum,ray_sum]
  · have hh : lengthSq b = (u/16)^2 * lengthSq (ray j) := by
      simp only [lengthSq,b,Pi.smul_apply,smul_eq_mul,mul_pow,← mul_sum]
    rw [hh,ray_length]
    nlinarith [mul_nonneg (sq_nonneg u) (reciprocal hn).1.le]
  · intro i
    have he : |2*π*b i| ≤ π/2 := by
      rw [abs_mul,abs_of_pos (show 0 < 2*π by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left (hb i) pi_pos.le,mul_le_mul_of_nonneg_left hv pi_pos.le,pi_pos]
    have h := Real.mul_le_sin (abs_nonneg _) he
    have hs : sin |2*π*b i| ≤ |sin (2*π*b i)| := by
      rcases le_total 0 (2*π*b i) with h'|h'
      · rw [abs_of_nonneg h']; exact le_abs_self _
      rw [abs_of_nonpos h',sin_neg]
      exact neg_le_abs _
    refine le_trans ?_ (h.trans hs)
    rw [abs_mul,abs_of_pos (by positivity : 0 < 2*π),show 2/π*(2*π*|b i|)=4*|b i| by field_simp; ring]
    simp only [b,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (show 0 < u/16 by positivity)]
    linarith [mul_le_mul_of_nonneg_left (hk i (mem_univ _)) hu.le]
  constructor
  · rw [pi_norm_le_iff_of_nonneg (by positivity)]
    simpa using hb
  have hh : lengthSq b = (u/16)^2 * lengthSq (ray j) := by
    simp only [lengthSq,b,Pi.smul_apply,smul_eq_mul,mul_pow,← mul_sum]
  rw [hh,ray_length]
  nlinarith [mul_nonneg (sq_nonneg u) (reciprocal hn).1.le]

end Roots
end MaxwellNetwork
