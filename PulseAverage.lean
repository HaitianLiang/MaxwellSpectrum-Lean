import PulseJump

/-! The averaged increment estimate and an overlap argument without any differentiation of a spatial selector. -/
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

def pulseAvg (f : Full n → ℝ) (v : ℝ) (z : Full n) :=
  ∫⁻ d in ball (0:Space n) v, pulseJump f d z

theorem pulseJump_joint (hn : 3 ≤ n) {f : Full n → ℝ} (hf : testClass f) :
    Measurable (fun p : Full n × Space n => pulseJump f p.2 p.1) :=
  ((((full_test_meas hn hf).comp measurable_fst).sub ((full_test_meas hn hf).comp
    (measurable_fst.fst.prodMk (measurable_fst.snd.add measurable_snd)))).pow_const (2:ℕ)).ennreal_ofReal

theorem pulseAvg_meas (hn : 3 ≤ n) {f : Full n → ℝ} (hf : testClass f) (v : ℝ) :
    Measurable (pulseAvg f v) := (pulseJump_joint hn hf).lintegral_prod_right'

theorem pulse_avg (hn : 3 ≤ n) {T R K u : ℝ} (ht : 0 < T) (H : PulseWindow n (T/2) R K u)
    (hv : speed n (T/2) ≤ 1) (hu : u ≤ 1/2) {f : Full n → ℝ} (hf : testClass f)
    {b : Coord n} {c : ℝ} (hc : driftControl b c) (hb : ‖b‖ ≤ u/16) (hturn : lengthSq b ≤ T/2) :
    driftInside hn T (R/2) (pulseAvg f (2*(c*u))) ≤
      volume (ball (0:Space n) (2*(c*u))) *
        (pulseBillTotal n (T/2) * ENNReal.ofReal (physicalEnergy hn T f)) := by
  haveI := maxwell_probability hn ht
  let S := driftRegion n (R/2)
  let μ := maxwellMeasure hn T
  let F (z : State n) (d : Space n) := S.indicator (pulseJump f d) z.val
  have hm : Measurable (Function.uncurry F) := by
    let g := fun p : State n × Space n => (p.1.val,p.2)
    have hg : Measurable g := (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd
    have hh := ((pulseJump_joint hn hf).comp hg).indicator (hg.fst (driftRegion_meas n (R/2)))
    exact hh
  have he (z : State n) : S.indicator (pulseAvg f (2*(c*u))) z.val =
      ∫⁻ d in ball 0 (2*(c*u)), F z d := by
    by_cases h : z.val ∈ S
    · simp [F,h,pulseAvg]
    simp [F,h]
  change (∫⁻ z : State n, S.indicator _ z.val ∂μ) ≤ _
  simp_rw [he]
  rw [lintegral_lintegral_swap hm.aemeasurable,mul_comm (volume _),← setLIntegral_const]
  refine setLIntegral_mono' measurableSet_ball fun d hd => ?_
  rw [mem_ball,dist_zero_right] at hd
  exact pulse_jump hn ht H hv hu hf hc hb hturn hd.le

theorem pulse_overlap (hn : 3 ≤ n) {f : Full n → ℝ} (hf : testClass f)
    {r : ℝ} (hr : 0 < r) (a : Torus n) {x y : Space n} (hd : ‖x-y‖ ≤ r) :
    volume (ball (0:Space n) r) * driftSquare f a x y ≤
      2 * pulseAvg f (2*r) (a,x) + 2 * pulseAvg f (2*r) (a,y) := by
  let h := fun d => x-y+d
  have hm (q : Space n) : Measurable (fun d => pulseJump f d (a,q)) :=
    (pulseJump_joint hn hf).comp ((measurable_const (a := (a,q))).prodMk (measurable_id (α := Space n)))
  have he : (∫⁻ d in ball (0:Space n) r, pulseJump f (h d) (a,y)) ≤ pulseAvg f (2*r) (a,y) := by
    conv_rhs => rw [pulseAvg,← lintegral_indicator measurableSet_ball,← lintegral_add_left_eq_self _ (x-y)]
    refine le_trans (setLIntegral_mono' measurableSet_ball (g := fun d =>
      (ball (0:Space n) (2*r)).indicator (fun e => pulseJump f e (a,y)) (h d)) fun d hd' => ?_)
      (setLIntegral_le_lintegral _ _)
    refine (Set.indicator_of_mem (show h d ∈ ball (0:Space n) (2*r) from ?_) (fun e => pulseJump f e (a,y))).ge
    rw [mem_ball,dist_zero_right] at hd' ⊢
    exact (norm_add_le _ _).trans_lt (by linarith)
  have h₀ (d : Space n) : driftSquare f a x y ≤ 2*pulseJump f d (a,x) + 2*pulseJump f (h d) (a,y) := by
    simp only [pulseJump,h,show y+(x-y+d)=x+d by abel]
    rw [sub_sq_comm (f (a,y))]
    exact wind_triangle _ _ _
  have hh := lintegral_mono (μ := volume.restrict (ball (0:Space n) r)) h₀
  rw [lintegral_add_left (measurable_const.mul (hm _)),lintegral_const_mul _ (hm _),
    lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞) ≠ ⊤),setLIntegral_const,mul_comm] at hh
  exact hh.trans (add_le_add (mul_le_mul_left' (lintegral_mono'
    (Measure.restrict_mono (ball_subset_ball (by linarith : r ≤ 2*r)) le_rfl) le_rfl) _)
    (mul_le_mul_left' he _))

end Roots
end MaxwellNetwork
