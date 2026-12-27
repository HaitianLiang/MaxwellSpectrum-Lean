import SmallBall

/-! Uniform negative moments of every integer order for the random planar covariance determinant. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
open Pair.Rotating

namespace Sew
open scoped ENNReal

def thresholdD (t : ℝ) (k : ℕ) := contrast t / (64*8^k)
def boundD (t : ℝ) (m k : ℕ) := ((thresholdD t k)⁻¹)^m
def rhoD (t : ℝ) := 1-contrast t/32
def seqD (t : ℝ) (m k : ℕ) := boundD t m (k+1) * rhoD t ^ (2^k)

theorem rho_range {t : ℝ} (ht : 0 < t) : 0 < rhoD t ∧ rhoD t < 1 := by
  have hc := contrast_range ht
  unfold rhoD; constructor <;> linarith [hc.1,hc.2]

theorem threshold_pos {t : ℝ} (ht : 0 < t) (k : ℕ) : 0 < thresholdD t k := by
  have hc := (contrast_range ht).1
  unfold thresholdD; positivity

theorem bound_pos {t : ℝ} (ht : 0 < t) (m k : ℕ) : 0 < boundD t m k :=
  pow_pos (inv_pos.mpr (threshold_pos ht k)) _

theorem seq_pos {t : ℝ} (ht : 0 < t) (m k : ℕ) : 0 < seqD t m k :=
  mul_pos (bound_pos ht _ _) (pow_pos (rho_range ht).1 _)

theorem seq_sum {t : ℝ} (ht : 0 < t) (m : ℕ) : Summable (seqD t m) := by
  have hpow : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_atTop_mono (fun k => (Nat.lt_two_pow_self (n := k)).le) tendsto_id
  have hr := rho_range ht
  have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr.1.le hr.2).comp hpow).const_mul ((8:ℝ)^m)
  rw [mul_zero] at h
  apply summable_of_ratio_norm_eventually_le (r := 1/2) (by norm_num)
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with k hk
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (seq_pos ht _ _),abs_of_pos (seq_pos ht _ _)]
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_of_lt hk) (seq_pos ht m k).le)
  change seqD t m (k+1) ≤ 8^m * rhoD t ^ (2^k) * seqD t m k
  have hb (n : ℕ) : boundD t m (n+1) = 8^m * boundD t m n := by
    unfold boundD thresholdD
    rw [← mul_pow]
    congr 1
    simp only [inv_div,pow_succ]
    ring
  rw [seqD,seqD,hb (k+1),pow_succ (2:ℕ) k,pow_mul]
  exact le_of_eq (by ring)

theorem threshold_limit (t : ℝ) : Tendsto (thresholdD t) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (8:ℝ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  exact (h.const_mul_atTop (by norm_num : (0:ℝ) < 64)).const_div_atTop _

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (B : PinnedGaussian μ)

def pieceD (t a l : ℝ) (m k : ℕ) :=
  (smallDet B t a l (thresholdD t k)).indicator (fun _ => ENNReal.ofReal (boundD t m (k+1)))

theorem piece_meas (t a l : ℝ) (m k : ℕ) : Measurable (pieceD B t a l m k) :=
  measurable_const.indicator (small_meas B _ _ _ _)

def inverseD (t a l : ℝ) (m : ℕ) (ω : Ω) := ((matrix t a l (B.path ω)).det⁻¹)^m

theorem inverse_meas (t a l : ℝ) (m : ℕ) : Measurable (inverseD B t a l m) :=
  (matrix_measurable B t a (measurable_const (a := l)) measurable_id).det.inv.pow_const m

theorem inverse_nn (t a l : ℝ) (m : ℕ) (ω : Ω) : 0 ≤ inverseD B t a l m ω :=
  pow_nonneg (inv_nonneg.mpr (det_nonneg (leg_continuous B t a l ω))) m

theorem inverse_cover {t : ℝ} (ht : 0 < t) (a l : ℝ) (m : ℕ) :
    ∀ᵐ ω ∂μ, ENNReal.ofReal (inverseD B t a l m ω) ≤ ENNReal.ofReal (boundD t m 0) +
      ∑' k : ℕ, pieceD B t a l m k ω := by
  filter_upwards [matrix_good B ht a l] with ω hw
  let D := (matrix t a l (B.path ω)).det
  have hn : ∃ k, thresholdD t k < D :=
    ((threshold_limit t).eventually (gt_mem_nhds hw.2.2)).exists
  have hu : ENNReal.ofReal (inverseD B t a l m ω) ≤ ENNReal.ofReal (boundD t m (Nat.find hn)) :=
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (inv_nonneg.mpr hw.2.2.le)
      (by simpa only [one_div] using one_div_le_one_div_of_le (threshold_pos ht _) (Nat.find_spec hn).le) m)
  refine hu.trans ?_
  cases he : Nat.find hn with
  | zero => exact le_add_right le_rfl
  | succ k =>
    have hD : ω ∈ smallDet B t a l (thresholdD t k) :=
      not_lt.mp (Nat.find_min hn (by rw [he]; exact Nat.lt_succ_self k))
    refine le_trans ?_ (le_add_left le_rfl)
    refine le_trans ?_ (ENNReal.le_tsum (f := fun n => pieceD B t a l m n ω) k)
    rw [pieceD,indicator_of_mem hD]


variable [IsProbabilityMeasure μ]

theorem piece_int (hB : BridgeLaw B) {t : ℝ} (ht : 0 < t) (a l : ℝ) (m k : ℕ) :
    (∫⁻ ω, pieceD B t a l m k ω ∂μ) ≤ ENNReal.ofReal (seqD t m k) := by
  unfold pieceD seqD
  rw [lintegral_indicator_const (small_meas B _ _ _ _),ENNReal.ofReal_mul (bound_pos ht _ _).le,
    ENNReal.ofReal_pow (rho_range ht).1.le]
  exact mul_le_mul_left' (det_tail B hB ht k a l) _

def inverseBound (t : ℝ) (m : ℕ) := boundD t m 0 + ∑' k, seqD t m k

theorem inverse_estimate (hB : BridgeLaw B) {t : ℝ} (ht : 0 < t) (a l : ℝ) (m : ℕ) :
    (∫⁻ ω, ENNReal.ofReal (inverseD B t a l m ω) ∂μ) ≤ ENNReal.ofReal (inverseBound t m) := by
  apply le_trans (lintegral_mono_ae (inverse_cover B ht a l m))
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
    lintegral_tsum (fun k => (piece_meas B t a l m k).aemeasurable),inverseBound,
    ENNReal.ofReal_add (bound_pos ht _ _).le (tsum_nonneg (fun k => (seq_pos ht m k).le)),
    ENNReal.ofReal_tsum_of_nonneg (fun k => (seq_pos ht m k).le) (seq_sum ht m)]
  exact add_le_add le_rfl (ENNReal.tsum_le_tsum (piece_int B hB ht a l m))

theorem inverse_integrable (hB : BridgeLaw B) {t : ℝ} (ht : 0 < t) (a l : ℝ) (m : ℕ) :
    Integrable (inverseD B t a l m) μ :=
  ⟨(inverse_meas B t a l m).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (inverse_nn B t a l m))).mpr
      ((inverse_estimate B hB ht a l m).trans_lt ENNReal.ofReal_lt_top)⟩

/-- All constants are uniform over the starting angle and the lifted angular change.
The positive time is fixed, so no log-gradient estimate follows here. -/
theorem wiener_inverse_moments (A : Wiener μ) {t : ℝ} (ht : 0 < t) (m : ℕ) :
    ∃ C : ℝ, ∀ a l : ℝ, (∀ᵐ ω ∂μ, 0 < (matrix t a l (fluctuation A ω)).det) ∧
      Integrable (fun ω => ((matrix t a l (fluctuation A ω)).det⁻¹)^m) μ ∧
      (∫ ω, ((matrix t a l (fluctuation A ω)).det⁻¹)^m ∂μ) ≤ C := by
  refine ⟨inverseBound t m,?_⟩
  intro a l
  have hB := pinned_law A
  have hi := inverse_integrable (pinned A) hB ht a l m
  refine ⟨(matrix_good (pinned A) ht a l).mono (fun _ h => h.2.2),hi,?_⟩
  have he := inverse_estimate (pinned A) hB ht a l m
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall (inverse_nn (pinned A) t a l m))] at he
  have hn : 0 ≤ inverseBound t m :=
    add_nonneg (bound_pos ht _ _).le (tsum_nonneg (fun k => (seq_pos ht m k).le))
  exact (ENNReal.ofReal_le_ofReal_iff hn).mp he

end Sew

end Lift
end Vision
end BridgeSpectrum

