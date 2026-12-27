import DriftTilt

/-! An integrated cost for the two spatial segments and the two opposite angular segments on one side of a centered Gaussian. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


theorem driftJ_meas (hn : 3 ≤ n) {f : Full n → ℝ} (hf : testClass f) (t : ℝ) :
    Measurable (driftJ hn f t) := patch_meas t (driftFee_meas hn hf)

theorem driftArc_meas (hn : 3 ≤ n) {f : Full n → ℝ} (hf : testClass f) (t : ℝ) (b : Coord n) :
    Measurable (fun y => driftArc hn f t y b) :=
  ((driftJ_meas hn hf t).comp (show Measurable (fun p : Coord n × ℝ => p.1+p.2 • b)
    by fun_prop)).lintegral_prod_right'

theorem driftPrice_meas (hn : 3 ≤ n) {f : Full n → ℝ} (hf : testClass f) (t : ℝ) (b : Coord n) :
    Measurable (fun y => driftPrice hn f t y b) := by
  have h := driftJ_meas hn hf t
  have a := driftArc_meas hn hf t b
  exact measurable_const.mul ((h.add a).add ((h.comp (measurable_id.add_const _)).add a))

theorem driftArc_cost (hn : 3 ≤ n) {f : Full n → ℝ} (hf : testClass f)
    {t c : ℝ} (ht : 0 < t) {b : Coord n} (hc : driftControl b c) (i : Fin n) :
    (∫⁻ x, driftWeight t b x * driftArc hn f t (x+halfRay i) b ∂angleLaw n t) ≤
      driftToll t * windCloud t i (windPatch t (driftFee hn f)) := by
  let A (x : Coord n) (s : ℝ) := driftJ hn f t (x+halfRay i+s • b)
  have hm : Measurable (Function.uncurry A) := (driftJ_meas hn hf t).comp
    (show Measurable (fun p : Coord n × ℝ => p.1+halfRay i+p.2 • b) by fun_prop)
  have hme : Measurable (fun p : Coord n × ℝ => driftWeight t b p.1 * A p.1 p.2) :=
    ((driftWeight_meas t b).comp measurable_fst).mul hm
  have he (x) : driftWeight t b x * driftArc hn f t (x+halfRay i) b =
      ∫⁻ s in Set.Icc (0:ℝ) 1, driftWeight t b x * A x s :=
    (lintegral_const_mul _ (show Measurable (A x) from
      (driftJ_meas hn hf t).comp (show Measurable (fun s : ℝ => x+halfRay i+s • b)
        by fun_prop))).symm
  simp_rw [he]
  rw [lintegral_lintegral_swap (f := fun x s => driftWeight t b x * A x s) hme.aemeasurable]
  refine le_trans (setLIntegral_mono' measurableSet_Icc (g := fun _ =>
    driftToll t * windCloud t i (windPatch t (driftFee hn f))) ?_) (by simp)
  intro s hs
  have h := drift_transport ht hc hs (F := fun y => driftJ hn f t (y+halfRay i))
    ((driftJ_meas hn hf t).comp (measurable_id.add_const _))
  unfold A
  simp_rw [add_right_comm _ (halfRay i)]
  exact h

def driftBill (n : ℕ) := 4 * (3 * driftDim n) * 4

theorem driftHalf_cost (hn : 3 ≤ n) {f : Full n → ℝ} (hf : testClass f)
    {t c : ℝ} (ht : 0 < t) {b : Coord n} (hc : driftControl b c) (i : Fin n) :
    (∫⁻ x, driftWeight t b x * driftPrice hn f t (x+halfRay i) b ∂angleLaw n t) ≤
      driftBill n * (driftToll t * windCloud t i (windPatch t (driftFee hn f))) := by
  let W := driftWeight t b
  let F (x : Coord n) := driftJ hn f t (x+halfRay i)
  let H (x : Coord n) := driftArc hn f t (x+halfRay i) b
  let G (x : Coord n) := driftJ hn f t (x+halfRay i+b)
  have hw : Measurable W := driftWeight_meas t b
  have hF : Measurable F := (driftJ_meas hn hf t).comp (measurable_id.add_const _)
  have hG : Measurable G := (driftJ_meas hn hf t).comp ((measurable_id.add_const _).add_const _)
  have hH : Measurable H := (driftArc_meas hn hf t b).comp (measurable_id.add_const _)
  let B := driftToll t * windCloud t i (windPatch t (driftFee hn f))
  have h₁ : (∫⁻ x, W x * F x ∂angleLaw n t) ≤ B := by
    have h := drift_transport ht hc (s := 0) ⟨le_rfl,zero_le_one⟩ hF
    simp only [zero_smul,add_zero] at h
    exact h
  have h₂ : (∫⁻ x, W x * H x ∂angleLaw n t) ≤ B := driftArc_cost hn hf ht hc i
  have h₃ : (∫⁻ x, W x * G x ∂angleLaw n t) ≤ B := by
    have h := drift_transport ht hc (s := 1) ⟨zero_le_one,le_rfl⟩ hF
    simp only [one_smul] at h
    unfold G
    simp_rw [add_right_comm _ (halfRay i)]
    exact h
  have h (x) : W x * driftPrice hn f t (x+halfRay i) b =
      4 * (3 * driftDim n) * (W x * F x + W x * H x + (W x * G x + W x * H x)) := by
    rw [driftPrice,mul_left_comm]
    simp only [mul_add,F,H,G]
  change (∫⁻ x, W x * _ ∂angleLaw n t) ≤ _
  simp_rw [h]
  rw [lintegral_const_mul _ (((hw.mul hF).add (hw.mul hH)).add ((hw.mul hG).add (hw.mul hH))),
    lintegral_add_left ((hw.mul hF).add (hw.mul hH)),lintegral_add_left (hw.mul hF),
    lintegral_add_left (hw.mul hG)]
  refine (mul_le_mul_left' (add_le_add (add_le_add h₁ h₂) (add_le_add h₃ h₂)) _).trans (le_of_eq ?_)
  change _ = driftBill n * B
  unfold driftBill
  ring

end Roots
end MaxwellNetwork
