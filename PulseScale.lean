import PulseAverage

/-! Contractions do not enlarge the averaged cost except for the explicit Jacobian. The truncation is applied to the initial position. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


open Metric

theorem pulse_shrink_meas (a : ℝ) : Measurable (shrinkPoint (n := n) a) :=
  measurable_fst.prodMk (measurable_const.smul measurable_snd)

theorem pulse_inside (hn : 3 ≤ n) {T a : ℝ} (ht : 0 < T) (ha : driftScale T ≤ a)
    (hu : a ≤ 1) (r : ℝ) {g : Full n → ℝ≥0∞} (hg : Measurable g) :
    driftVolume n T * driftInside hn T r (g ∘ shrinkPoint a) ≤ driftInside hn T r g := by
  have hp : 0 < driftScale T := by unfold driftScale; positivity
  have hx := hp.trans_le ha
  let G := (driftRegion n r).indicator g
  have hG : Measurable G := hg.indicator (driftRegion_meas _ _)
  have h := dilation_law hn ht hx hu hG
  have hh : driftInside hn T r (g ∘ shrinkPoint a) ≤
      ENNReal.ofReal (((driftScale T)^spatialDim n)⁻¹) * driftInside hn T r g := by
    refine le_trans ?_ (h.trans (mul_le_mul_right' (ENNReal.ofReal_le_ofReal
      ((inv_le_inv₀ (by positivity) (by positivity)).mpr (pow_le_pow_left₀ hp.le ha _))) _))
    refine lintegral_mono fun z => ?_
    by_cases hz : z.val ∈ driftRegion n r
    · have hm : shrinkPoint a z.val ∈ driftRegion n r := by
        change a • z.val.2 ∈ ball 0 r
        change z.val.2 ∈ ball 0 r at hz
        rw [mem_ball,dist_zero_right] at hz ⊢
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos hx]
        exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans_lt hz
      simp only [G,Set.indicator_of_mem hz,Set.indicator_of_mem hm,Function.comp_apply]
      apply le_mul_of_one_le_left'
      apply one_le_pow₀
      apply ENNReal.one_le_ofReal.mpr
      apply one_le_exp
      exact div_nonneg (mul_nonneg (by nlinarith) ((sq_nonneg _).trans (spatial_sq_bound hn _)))
        (by positivity)
    simp [hz]
  refine (mul_le_mul_left' hh _).trans (le_of_eq ?_)
  rw [← mul_assoc,drift_volume_cancel ht,one_mul]

def pulseDiff (f : Full n → ℝ) (a b : ℝ) (z : Full n) :=
  ENNReal.ofReal ((f (shrinkPoint a z)-f (shrinkPoint b z))^2)

theorem pulseDiff_meas (hn : 3 ≤ n) {f : Full n → ℝ} (hf : testClass f) (a b : ℝ) :
    Measurable (pulseDiff f a b) :=
  ((((full_test_meas hn hf).comp (pulse_shrink_meas a)).sub
    ((full_test_meas hn hf).comp (pulse_shrink_meas b))).pow_const (2:ℕ)).ennreal_ofReal

theorem pulse_overlap_scaled (hn : 3 ≤ n) {T a b r L : ℝ} (ht : 0 < T)
    (ha : driftScale T ≤ a) (ha' : a ≤ 1) (hb : driftScale T ≤ b) (hb' : b ≤ 1)
    (hr : 0 < r) (hd : |a-b| * L ≤ r) {f : Full n → ℝ} (hf : testClass f) :
    volume (ball (0:Space n) r) * (driftVolume n T * driftInside hn T L (pulseDiff f a b)) ≤
      4 * driftInside hn T L (pulseAvg f (2*r)) := by
  let S := driftRegion n L
  let F (v : ℝ) := S.indicator (pulseAvg f (2*r) ∘ shrinkPoint v)
  have hF (v) : Measurable (fun z : State n => F v z.val) :=
    (((pulseAvg_meas hn hf _).comp (pulse_shrink_meas _)).indicator
      (driftRegion_meas _ _)).comp measurable_subtype_coe
  have h (z : State n) : volume (ball (0:Space n) r) * S.indicator (pulseDiff f a b) z.val ≤
      2 * F a z.val + 2 * F b z.val := by
    by_cases hz : z.val ∈ S
    · have hq : ‖z.val.2‖ < L := by simpa [S,driftRegion] using hz
      have h' : ‖a • z.val.2 - b • z.val.2‖ ≤ r := by
        rw [← sub_smul,norm_smul,Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_left hq.le (abs_nonneg _)).trans hd
      simp only [F,Set.indicator_of_mem hz]
      exact pulse_overlap hn hf hr z.val.1 h'
    simp [hz]
  have hh := lintegral_mono (μ := maxwellMeasure hn T) h
  rw [lintegral_const_mul' _ _ measure_ball_lt_top.ne,lintegral_add_left
    (measurable_const.mul (hF a)),lintegral_const_mul _ (hF a),lintegral_const_mul _ (hF b)] at hh
  rw [mul_left_comm]
  refine (mul_le_mul_left' hh _).trans ?_
  rw [mul_add,mul_left_comm (driftVolume _ _) 2,mul_left_comm (driftVolume _ _) 2]
  exact (add_le_add (mul_le_mul_left' (pulse_inside hn ht ha ha' L (pulseAvg_meas hn hf (2*r))) 2)
    (mul_le_mul_left' (pulse_inside hn ht hb hb' L (pulseAvg_meas hn hf (2*r))) 2)).trans
      (le_of_eq (by ring))

end Roots
end MaxwellNetwork
