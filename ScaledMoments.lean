import ProfileJets

/-! Uniform small-time inverse moments by choosing the oscillation frequency before the dyadic decomposition. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
open Pair.Rotating

namespace Sew
open scoped ENNReal

namespace Regularity
open Metric

theorem frequency {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    ∃ j : ℕ, 1 ≤ 4^j*t ∧ 4^j*t ≤ 4 := by
  have H : ∃ j : ℕ, 1 ≤ (4:ℝ)^j*t := by
    obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (1/t) (by norm_num : (1:ℝ) < 4)
    exact ⟨j, ((div_lt_iff₀ ht).mp hj).le⟩
  refine ⟨Nat.find H,Nat.find_spec H,?_⟩
  cases e : Nat.find H with
  | zero => simpa using (ht'.trans (by norm_num : (1:ℝ) ≤ 4))
  | succ j =>
    have h : ¬1 ≤ (4:ℝ)^j*t := Nat.find_min H (by rw [e]; omega)
    rw [pow_succ]; linarith

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (B : PinnedGaussian μ)
variable [IsProbabilityMeasure μ]

theorem small_scaled (hB : BridgeLaw B) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (k : ℕ) (a l : ℝ) :
    μ (smallDet B t a l (t/4*thresholdD 1 k)) ≤ ENNReal.ofReal (rhoD 1) ^ (2^k) := by
  obtain ⟨j,hj,hj'⟩ := frequency ht ht'
  apply det_iterate B hB k
  intro b m
  apply rare B hB zero_lt_one (by positivity) (j+k)
  · rw [pow_add,mul_pow,← pow_mul, mul_comm j, pow_mul]
    rw [show (2:ℝ)^2 = 4 by norm_num, sq ((2:ℝ)^k)]
    have h : 1 ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
    have hp : 0 < (2:ℝ)^k := by positivity
    calc
      _ ≤ 4^j*t * 2^k := le_trans hj (le_mul_of_one_le_right (by positivity) h)
      _ = _ := by field_simp; ring
  · rw [pow_add,thresholdD,show (8:ℝ)^k = 4^k*2^k by rw [← mul_pow]; norm_num]
    have hc := (contrast_range (t := 1) zero_lt_one).1
    calc
      _ = (4^j*t) * contrast 1 / 128 := by field_simp; ring
      _ ≤ _ := by nlinarith

def scaledPiece (t a l : ℝ) (m k : ℕ) :=
  (smallDet B t a l (t/4*thresholdD 1 k)).indicator (fun _ => ENNReal.ofReal (boundD 1 m (k+1)))

omit [IsProbabilityMeasure μ] in
theorem scaled_cover {t : ℝ} (ht : 0 < t) (a l : ℝ) (m : ℕ) :
    ∀ᵐ ω ∂μ, ENNReal.ofReal ((t/4)^m * inverseD B t a l m ω) ≤ ENNReal.ofReal (boundD 1 m 0) +
      ∑' k : ℕ, scaledPiece B t a l m k ω := by
  filter_upwards [matrix_good B ht a l] with ω hw
  let D := (matrix t a l (B.path ω)).det
  have hd : 0 < D := hw.2.2
  have hn : ∃ k, t/4*thresholdD 1 k < D := by
    have he := (threshold_limit 1).const_mul (t/4)
    rw [mul_zero] at he
    exact (he.eventually (gt_mem_nhds hd)).exists
  have hu : ENNReal.ofReal ((t/4)^m * inverseD B t a l m ω) ≤
      ENNReal.ofReal (boundD 1 m (Nat.find hn)) := by
    unfold inverseD boundD
    rw [← mul_pow]
    apply ENNReal.ofReal_le_ofReal
    change (t/4 * D⁻¹)^m ≤ _
    apply pow_le_pow_left₀ (by positivity)
    rw [← div_eq_mul_inv,div_le_iff₀ hd,inv_mul_eq_div,le_div_iff₀ (threshold_pos zero_lt_one _)]
    exact (Nat.find_spec hn).le
  refine hu.trans ?_
  cases he : Nat.find hn with
  | zero => exact le_add_right le_rfl
  | succ k =>
    have hD : ω ∈ smallDet B t a l (t/4*thresholdD 1 k) :=
      not_lt.mp (Nat.find_min hn (by rw [he]; exact Nat.lt_succ_self k))
    refine le_trans ?_ (le_add_left le_rfl)
    refine le_trans ?_ (ENNReal.le_tsum (f := fun n => scaledPiece B t a l m n ω) k)
    rw [scaledPiece,indicator_of_mem hD]

theorem scaled_moment (hB : BridgeLaw B) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (a l : ℝ) (m : ℕ) :
    (t/4)^m * (∫ ω, inverseD B t a l m ω ∂μ) ≤ inverseBound 1 m := by
  have hp : ∀ k, (∫⁻ ω, scaledPiece B t a l m k ω ∂μ) ≤ ENNReal.ofReal (seqD 1 m k) := by
    intro k
    unfold scaledPiece seqD
    rw [lintegral_indicator_const (small_meas B _ _ _ _),ENNReal.ofReal_mul (bound_pos zero_lt_one _ _).le,
      ENNReal.ofReal_pow (rho_range zero_lt_one).1.le]
    exact mul_le_mul_left' (small_scaled B hB ht ht' k a l) _
  have hb : ∀ k, Measurable (scaledPiece B t a l m k) :=
    fun _ => measurable_const.indicator (small_meas B _ _ _ _)
  have hn : 0 ≤ inverseBound 1 m :=
    add_nonneg (bound_pos zero_lt_one _ _).le (tsum_nonneg (fun k => (seq_pos zero_lt_one m k).le))
  rw [← integral_const_mul,← ENNReal.ofReal_le_ofReal_iff hn,ofReal_integral_eq_lintegral_ofReal
    ((inverse_integrable B hB ht a l m).const_mul _) (Eventually.of_forall
      (fun ω => mul_nonneg (by positivity) (inverse_nn B _ _ _ _ ω)))]
  apply le_trans (lintegral_mono_ae (scaled_cover B ht a l m))
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
    lintegral_tsum (fun k => (hb k).aemeasurable),inverseBound,
    ENNReal.ofReal_add (bound_pos zero_lt_one _ _).le (tsum_nonneg (fun k => (seq_pos zero_lt_one m k).le)),
    ENNReal.ofReal_tsum_of_nonneg (fun k => (seq_pos zero_lt_one m k).le) (seq_sum zero_lt_one m)]
  exact add_le_add le_rfl (ENNReal.tsum_le_tsum hp)

end Regularity

end Sew

end Lift
end Vision
end BridgeSpectrum

