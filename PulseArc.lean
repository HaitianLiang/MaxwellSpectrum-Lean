import PulseTilt

/-! Angular transport after centering at an arbitrary winding, using one of two opposite short turns. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


def pulseCloud (t : ℝ) (i : Coord n) (J : Coord n → ℝ≥0∞) :=
  ∫⁻ x, radial t x * J (x+i) ∂angleLaw n t

theorem pulseArc_meas {J : Coord n → ℝ≥0∞} (hJ : Measurable J) (b : Coord n) :
    Measurable (fun y => pulseArc J y b) :=
  ((hJ).comp (show Measurable (fun p : Coord n × ℝ => p.1+p.2 • b)
    by fun_prop)).lintegral_prod_right'

theorem pulseRoute_meas {J : Coord n → ℝ≥0∞} (hJ : Measurable J) (b : Coord n) :
    Measurable (fun y => pulseRoute J y b) := by
  have h := hJ
  have a := pulseArc_meas hJ b
  exact measurable_const.mul ((h.add a).add ((h.comp (measurable_id.add_const _)).add a))

theorem pulseArc_cost {J : Coord n → ℝ≥0∞} (hJ : Measurable J)
    {t c : ℝ} (ht : 0 < t) {b : Coord n} (hc : driftControl b c) (hturn : lengthSq b ≤ t) (i : Coord n) :
    (∫⁻ x, driftWeight t b x * pulseArc J (x+i) b ∂angleLaw n t) ≤
      pulseToll t * pulseCloud t i J := by
  let A (x : Coord n) (s : ℝ) := J (x+i+s • b)
  have hm : Measurable (Function.uncurry A) := (hJ).comp
    (show Measurable (fun p : Coord n × ℝ => p.1+i+p.2 • b) by fun_prop)
  have hme : Measurable (fun p : Coord n × ℝ => driftWeight t b p.1 * A p.1 p.2) :=
    ((driftWeight_meas t b).comp measurable_fst).mul hm
  have he (x) : driftWeight t b x * pulseArc J (x+i) b =
      ∫⁻ s in Set.Icc (0:ℝ) 1, driftWeight t b x * A x s :=
    (lintegral_const_mul _ (show Measurable (A x) from
      (hJ).comp (show Measurable (fun s : ℝ => x+i+s • b)
        by fun_prop))).symm
  simp_rw [he]
  rw [lintegral_lintegral_swap (f := fun x s => driftWeight t b x * A x s) hme.aemeasurable]
  refine le_trans (setLIntegral_mono' measurableSet_Icc (g := fun _ =>
    pulseToll t * pulseCloud t i J) ?_) (by simp)
  intro s hs
  have h := pulse_transport ht hc hturn hs (F := fun y => J (y+i))
    ((hJ).comp (measurable_id.add_const _))
  unfold A
  simp_rw [add_right_comm _ (i)]
  exact h

def pulseBill (n : ℕ) := 4 * pulseFee n * 4

theorem pulseHalf_cost {J : Coord n → ℝ≥0∞} (hJ : Measurable J)
    {t c : ℝ} (ht : 0 < t) {b : Coord n} (hc : driftControl b c) (hturn : lengthSq b ≤ t) (i : Coord n) :
    (∫⁻ x, driftWeight t b x * pulseRoute J (x+i) b ∂angleLaw n t) ≤
      pulseBill n * (pulseToll t * pulseCloud t i J) := by
  let W := driftWeight t b
  let F (x : Coord n) := J (x+i)
  let H (x : Coord n) := pulseArc J (x+i) b
  let G (x : Coord n) := J (x+i+b)
  have hw : Measurable W := driftWeight_meas t b
  have hF : Measurable F := (hJ).comp (measurable_id.add_const _)
  have hG : Measurable G := (hJ).comp ((measurable_id.add_const _).add_const _)
  have hH : Measurable H := (pulseArc_meas hJ b).comp (measurable_id.add_const _)
  let B := pulseToll t * pulseCloud t i J
  have h₁ : (∫⁻ x, W x * F x ∂angleLaw n t) ≤ B := by
    have h := pulse_transport ht hc hturn (s := 0) ⟨le_rfl,zero_le_one⟩ hF
    simp only [zero_smul,add_zero] at h
    exact h
  have h₂ : (∫⁻ x, W x * H x ∂angleLaw n t) ≤ B := pulseArc_cost hJ ht hc hturn i
  have h₃ : (∫⁻ x, W x * G x ∂angleLaw n t) ≤ B := by
    have h := pulse_transport ht hc hturn (s := 1) ⟨zero_le_one,le_rfl⟩ hF
    simp only [one_smul] at h
    unfold G
    simp_rw [add_right_comm _ (i)]
    exact h
  have h (x) : W x * pulseRoute J (x+i) b =
      4 * pulseFee n * (W x * F x + W x * H x + (W x * G x + W x * H x)) := by
    rw [pulseRoute,mul_left_comm]
    simp only [mul_add,F,H,G]
  change (∫⁻ x, W x * _ ∂angleLaw n t) ≤ _
  simp_rw [h]
  rw [lintegral_const_mul _ (((hw.mul hF).add (hw.mul hH)).add ((hw.mul hG).add (hw.mul hH))),
    lintegral_add_left ((hw.mul hF).add (hw.mul hH)),lintegral_add_left (hw.mul hF),
    lintegral_add_left (hw.mul hG)]
  refine (mul_le_mul_left' (add_le_add (add_le_add h₁ h₂) (add_le_add h₃ h₂)) _).trans (le_of_eq ?_)
  change _ = pulseBill n * B
  unfold pulseBill
  ring

end Roots
end MaxwellNetwork
