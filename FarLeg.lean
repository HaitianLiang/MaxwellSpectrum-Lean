import GapCollapse

/-! One leg must wind through a large angle in a sufficiently thin neighborhood of either gate. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology ContDiff
namespace BridgeSpectrum
namespace Vision
namespace Lift
namespace Trial
open Pair

open Sew Sew.Regularity
open scoped ENNReal
def far (c d : ℝ) := ∀ n : ℤ, c ≤ |winding d n|

theorem near_cos {c d : ℝ} (_hc : 0 < c) (hc' : c < π/2) (h : ¬ far c d) : cos c ≤ |cos d| := by
  unfold far at h
  push_neg at h
  obtain ⟨n,hn⟩ := h
  have he := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith : c ≤ π) hn.le
  have hz : |(-1:ℝ)^n| = 1 := by rw [← Real.norm_eq_abs,norm_zpow]; simp
  rw [Real.cos_abs] at he
  refine (he.trans (le_abs_self _)).trans ?_
  rw [winding,cos_add_int_mul_pi,abs_mul,hz,one_mul]

theorem one_far {c d r : ℝ} (hc : 0 < c) (hc' : c < π/2) (hd : |cos d| ≤ cos c ^ 2/4)
    (hr : r ≤ cos c ^ 2/2) {z : Pose} (hz : z ∈ thin r) :
    far c (z.2.2-0) ∨ far c (z.2.2-d) := by
  by_contra! h
  have h₀ := Real.cos_pos_of_mem_Ioo (show c ∈ Ioo (-(π/2)) (π/2) from ⟨by linarith,hc'⟩)
  have hx := near_cos hc hc' h.1
  rw [sub_zero] at hx
  have hy := near_cos hc hc' h.2
  have hh := mul_le_mul hx hy h₀.le (abs_nonneg _)
  rw [← abs_mul,cos_sub,mul_add, mul_left_comm (cos z.2.2) (sin z.2.2)] at hh
  have hz' : |sin (2*z.2.2)| ≤ r := hz
  rw [sin_two_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hz'
  have he := hh.trans (abs_add_le _ _)
  simp only [abs_mul] at he
  have h₁ := mul_le_of_le_one_left (abs_nonneg (cos d)) (abs_cos_le_one z.2.2)
  have h₂ := mul_le_of_le_one_left (show 0 ≤ |cos z.2.2| * |cos d| by positivity)
    (abs_cos_le_one z.2.2)
  have h₃ : |cos z.2.2| * |sin d| ≤ |cos z.2.2| :=
    mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one d)
  nlinarith only [hr,hz',hd,he,h₁,h₂,mul_le_mul_of_nonneg_left h₃ (abs_nonneg (sin z.2.2)),
    sq_pos_of_pos h₀]

def damp (t c : ℝ) := exp (c^2/2 - c^2/(2*t))

theorem far_sum {t c d : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (hc : 0 < c) (hf : far c d) :
    (∑' n : ℤ, kernel1 (2*t) (winding d n)) ≤
      ENNReal.ofReal ((√(π*(2*t)))⁻¹ * freqFactor * damp t c) := by
  have h := kernel_sum zero_lt_one le_rfl d
  have W (n : ℤ) : exp (-(winding d n)^2/(2*t)) ≤ damp t c * exp (-(winding d n)^2/2) := by
    unfold damp
    rw [← exp_add,exp_le_exp]
    have hh := pow_le_pow_left₀ hc.le (hf n) 2
    rw [sq_abs] at hh
    rw [div_le_iff₀ (by positivity : 0 < 2*t),add_mul,sub_mul,div_mul_cancel₀ _ (by positivity)]
    linarith only [mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hh)]
  let P := (√(π*(2*t)))⁻¹ * damp t c * √(π*(2*1))
  have hP : 0 < P := by unfold P damp; positivity
  calc
    _ ≤ ENNReal.ofReal P * (∑' n : ℤ, kernel1 (2*1) (winding d n)) := by
      rw [← ENNReal.tsum_mul_left]
      apply ENNReal.tsum_le_tsum
      intro n
      rw [kernel1,kernel1,← ENNReal.ofReal_mul hP.le]
      apply ENNReal.ofReal_le_ofReal
      refine (mul_le_mul_of_nonneg_left (W n) (by positivity : 0 ≤ (√(π*(2*t)))⁻¹)).trans ?_
      apply le_of_eq
      unfold P
      rw [mul_assoc _ (√(π*(2*1))) _,← mul_assoc (√(π*(2*1))) _ _,
        mul_inv_cancel₀ (by positivity),one_mul,mul_one]
      ring
    _ ≤ _ := by
      refine (mul_le_mul_left' h _).trans ?_
      rw [← ENNReal.ofReal_mul hP.le]
      apply le_of_eq
      congr 1
      unfold P
      rw [mul_assoc _ (√(π*(2*1))) _,← mul_assoc (√(π*(2*1))) _ _,
        mul_inv_cancel₀ (by positivity),one_mul]
      ring


variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (B : PinnedGaussian μ) [IsProbabilityMeasure μ]
def peak (t c : ℝ) := baseFactor t * (peakFactor/t) * damp t c

theorem far_peak (hB : BridgeLaw B) {t c : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (hc' : 0 < c)
    (a x : ℝ) (hf : far c (x-a)) (q : Point) :
    series B (2*t) a x q ≤ ENNReal.ofReal (peak t c) := by
  have hc := inv_nn
  let C := (1+4*inverseBound 1 1)/t
  have hC : 0 < C := by unfold C; positivity
  have h (l : ℝ) : averaged B (2*t) a l (0,0) ≤ ENNReal.ofReal (1/(π*(2*t))*C) := by
    refine (center_plus B hB (by positivity) a l).trans ?_
    rw [mul_div_cancel_left₀ t (by norm_num : (2:ℝ) ≠ 0),
      ENNReal.ofReal_mul (by positivity : 0 ≤ 1/(π*(2*t)))]
    apply mul_le_mul_left'
    rw [← ENNReal.ofReal_one,← ENNReal.ofReal_add zero_le_one (integral_nonneg (inverse_nn B _ _ _ _))]
    apply ENNReal.ofReal_le_ofReal
    have hm := scaled_moment B hB ht ht' a l 1
    rw [pow_one] at hm
    exact (le_div_iff₀ ht).mpr (by linarith)
  refine (peak_bound B (by positivity) _ _ _).trans ?_
  calc
    _ ≤ (∑' n : ℤ, kernel1 (2*t) (winding (x-a) n)) *
        ENNReal.ofReal (1/(π*(2*t))*C) := by
      rw [← ENNReal.tsum_mul_right]
      exact ENNReal.tsum_le_tsum fun n => mul_le_mul_left' (h _) _
    _ ≤ ENNReal.ofReal ((√(π*(2*t)))⁻¹ * freqFactor * damp t c) * ENNReal.ofReal (1/(π*(2*t))*C) :=
      mul_le_mul_right' (far_sum ht ht' hc' hf) _
    _ = _ := by
      have := freq_pos
      have hD : 0 < damp t c := exp_pos _
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      unfold peak baseFactor C peakFactor
      ring

end Trial
end Lift
end Vision
end BridgeSpectrum

