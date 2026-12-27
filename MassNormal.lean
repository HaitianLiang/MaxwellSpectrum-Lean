import MassShift

/-! Polynomially controlled mass of the angular bridge. The lower estimate keeps the exact action of a single lift. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


def prefloor (n : ℕ) (t : ℝ) := ENNReal.ofReal (commonPeak t)^n

theorem prefloor_pos (n : ℕ) {t : ℝ} (ht : 0 < t) : 0 < prefloor n t :=
  pos_iff_ne_zero.mpr (pow_ne_zero _ (ENNReal.ofReal_pos.mpr
    (show 0 < commonPeak t by unfold commonPeak; positivity)).ne')

theorem prefloor_finite (n : ℕ) (t : ℝ) : prefloor n t < ⊤ :=
  ENNReal.pow_lt_top ENNReal.ofReal_lt_top

theorem angular_unit (hn : 3 ≤ n) {T : ℝ} (ht : 0 < T) (b : Coord n) :
    massFactor hn T b = ∫⁻ y, angularSum hn (T/2) b y ∂angleLaw n (T/2) := by
  haveI := midpoint_probability hn ht (b,0)
  simpa only [mul_one,lintegral_const,measure_univ] using
    angular_formula hn ht b (measurable_const (a := (1:ℝ≥0∞)))

theorem factor_lower (hn : 3 ≤ n) {T : ℝ} (ht : 0 < T) {b : Coord n} (hb : ∑ i, b i = 0) :
    prefloor n (T/2) * (radial T b * baseline n) ≤ massFactor hn T b := by
  have he : (∫⁻ x, radial (T/2) (b-x) ∂angleLaw n (T/2)) = radial T b * baseline n := by
    simpa only [mul_one,mul_div_cancel₀ T (by norm_num : (2:ℝ) ≠ 0),baseline_eq (half_pos ht)] using
      completed_square (half_pos ht) hb (measurable_const (a := (1:ℝ≥0∞)))
  have hm : Measurable (fun x => radial (T/2) (b-x)) :=
    (radial_meas _).comp (measurable_const.sub measurable_id)
  rw [angular_unit hn ht,← he,← lintegral_const_mul _ hm]
  refine lintegral_mono fun y => le_trans ?_ (ENNReal.le_tsum (f := sliceTerm hn (T/2) b y) 0)
  rw [sliceTerm,leg,shift_zero,zero_sub,← sub_eq_add_neg,mul_comm]
  exact mul_le_mul_left' (slice_lower hn (half_pos ht) _ _) _

theorem baseline_finite (n : ℕ) : baseline n < ⊤ := by
  have h : baseline n ≤ ∫⁻ _x : Coord n, (1:ℝ≥0∞) ∂angleLaw n 1 := by
    refine lintegral_mono fun x => ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr ?_)
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sum_nonneg fun _ _ => sq_nonneg _)) (by norm_num)
  exact h.trans_lt (by simp)

def actionMin (n : ℕ) := (1-1/(n:ℝ))/2

theorem factor_ray (hn : 3 ≤ n) {T : ℝ} (ht : 0 < T) (i : Fin n) :
    prefloor n (T/2) * (ENNReal.ofReal (exp (-actionMin n/T)) * baseline n)
      ≤ massFactor hn T (ray i) := by
  have h := factor_lower hn ht (ray_sum i)
  rw [radial,ray_length,show -(1-1/(n:ℝ))/(2*T) = -actionMin n/T by unfold actionMin; ring] at h
  exact h

theorem offset_bound {t : ℝ} (ht : 0 < t) (x : Coord n) :
    lengthSq (offset t x) ≤ t * lengthSq x := by
  rw [offset_length _ ht]
  apply mul_le_mul_of_nonneg_left _ ht.le
  rcases n with _|n
  · simp
  have h : (0:ℝ) < (n.succ:ℝ) := by positivity
  have he : 2*((∑ i, x i)/n.succ)*(∑ i, x i) =
      2*(n.succ:ℝ)*((∑ i, x i)/n.succ)^2 := by field_simp; ring
  rw [he]
  nlinarith [mul_nonneg h.le (sq_nonneg ((∑ i, x i)/n.succ))]

end Roots
end MaxwellNetwork
