import PulseMix

/-! Uniform translation bound for all admissible small spatial displacements, measured in the original posterior. -/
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

def pulseJump (f : Full n → ℝ) (d : Space n) (z : Full n) :=
  ENNReal.ofReal ((f z - f (z.1,z.2+d))^2)

theorem pulseJump_meas (hn : 3 ≤ n) {f : Full n → ℝ} (hf : testClass f) (d : Space n) :
    Measurable (pulseJump f d) :=
  (((full_test_meas hn hf).sub ((full_test_meas hn hf).comp
    (measurable_fst.prodMk (measurable_snd.add_const d)))).pow_const (2:ℕ)).ennreal_ofReal

theorem pulse_walk_eq (hn : 3 ≤ n) (t R : ℝ) (e y : Coord n)
    {f : Full n → ℝ} (hf : testClass f) (d : Space n) :
    pulseMarg hn t e ((driftRegion n (R/2)).indicator (pulseJump f d)) y =
      pulseWalk f (pulseStart hn t R e y) (y,0) (y,d) := by
  have h : Measurable (pulsePair hn t e y) :=
    joint_apply (F := pulsePair hn t e) (pulsePair_meas hn t e) measurable_const measurable_id
  have hm : Measurable (fun q => pulseJump f d (quotientPoint (y,q))) :=
    (pulseJump_meas hn hf d).comp ((measurable_const (a := project y)).prodMk (measurable_id (α := Space n)))
  have he : pulseWalk f (pulseStart hn t R e y) (y,0) (y,d) =
      ∫⁻ q, pulseJump f d (quotientPoint (y,q)) ∂pulseStart hn t R e y := by
    simp [pulseWalk,pulseJump,driftDelta,quotientPoint]
  rw [he,pulseStart,lintegral_withDensity_eq_lintegral_mul _ h hm,
    ← lintegral_indicator measurableSet_ball]
  refine lintegral_congr fun q => ?_
  by_cases hq : q ∈ ball (0:Space n) (R/2)
  · rw [Set.indicator_of_mem hq,Set.indicator_of_mem (show quotientPoint (y,q) ∈
      driftRegion n (R/2) from hq)]
    rfl
  rw [Set.indicator_of_not_mem hq,Set.indicator_of_not_mem (show quotientPoint (y,q) ∉
    driftRegion n (R/2) from hq),mul_zero]

theorem pulse_branch (hn : 3 ≤ n) {t R K u : ℝ} (H : PulseWindow n t R K u)
    (hv : speed n t ≤ 1) (hu : u ≤ 1/2) {f : Full n → ℝ} (hf : testClass f)
    (e : Coord n) {b : Coord n} {c : ℝ} (hc : driftControl b c) (hb : ‖b‖ ≤ u/16) (hturn : lengthSq b ≤ t)
    {d : Space n} (hd : ‖d‖ ≤ 2*(c*u)) :
    pulseCloud t (halfway e) (pulseMarg hn t e ((driftRegion n (R/2)).indicator (pulseJump f d))) ≤
      2 * (pulseBill n * (pulseToll t * pulseCloud t (halfway e) (pulseJ hn f t e))) := by
  let J := pulseJ hn f t e
  have hJ : Measurable J := pulseJ_meas hn hf _ _
  let G (a x : Coord n) := driftWeight t a x * pulseRoute J (x+halfway e) a
  have hm (a) : Measurable (G a) :=
    (driftWeight_meas t a).mul ((pulseRoute_meas hJ a).comp (measurable_id.add_const _))
  have h (x : Coord n) : radial t x *
      pulseMarg hn t e ((driftRegion n (R/2)).indicator (pulseJump f d)) (x+halfway e) ≤
      G b x + G (-b) x := by
    rw [pulse_walk_eq hn _ _ _ _ hf]
    have he (a) (ha : driftControl a c) (hs : ‖a‖ ≤ u/16) (hx : x ∈ driftHalf a) :
        radial t x * pulseWalk f (pulseStart hn t R e (x+halfway e))
          (x+halfway e,0) (x+halfway e,d) ≤ G a x := by
      unfold G
      rw [driftWeight,Set.indicator_of_mem hx]
      exact mul_le_mul_left' (pulse_route hn H hv hu hf e _ ha hs hd) _
    rcases drift_half_choice b x with hx|hx
    · exact (he b hc hb hx).trans le_self_add
    exact (he (-b) (drift_neg hc) (by simpa using hb) hx).trans le_add_self
  refine (lintegral_mono (μ := angleLaw n t) h).trans ?_
  rw [lintegral_add_left (hm b),two_mul]
  exact add_le_add (pulseHalf_cost hJ H.time hc hturn _) (pulseHalf_cost hJ H.time (drift_neg hc) (by simpa [lengthSq] using hturn) _)

def pulseBillTotal (n : ℕ) (t : ℝ) := 2 * (pulseBill n * pulseToll t)

theorem pulse_jump (hn : 3 ≤ n) {T R K u : ℝ} (ht : 0 < T) (H : PulseWindow n (T/2) R K u)
    (hv : speed n (T/2) ≤ 1) (hu : u ≤ 1/2) {f : Full n → ℝ} (hf : testClass f)
    {b : Coord n} {c : ℝ} (hc : driftControl b c) (hb : ‖b‖ ≤ u/16) (hturn : lengthSq b ≤ T/2)
    {d : Space n} (hd : ‖d‖ ≤ 2*(c*u)) :
    driftInside hn T (R/2) (pulseJump f d) ≤
      pulseBillTotal n (T/2) * ENNReal.ofReal (physicalEnergy hn T f) := by
  let D := windMass hn T
  suffices D * driftInside hn T (R/2) (pulseJump f d) ≤
      D * (pulseBillTotal n (T/2) * ENNReal.ofReal (physicalEnergy hn T f)) by
    simpa only [D,← mul_assoc,wind_cancel hn ht,one_mul] using mul_le_mul_left' this D⁻¹
  unfold D driftInside
  rw [mul_left_comm (windMass hn T),← driftFee_integral hn ht hf,
    pulse_mix hn ht ((pulseJump_meas hn hf d).indicator (driftRegion_meas n _)),
    pulse_mix hn ht (driftFee_meas hn hf),← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun k => ?_
  rw [mul_left_comm (pulseBillTotal n _)]
  apply mul_le_mul_left'
  rw [pulseBillTotal,mul_assoc,mul_assoc]
  exact pulse_branch hn H hv hu hf _ hc hb hturn hd

end Roots
end MaxwellNetwork
