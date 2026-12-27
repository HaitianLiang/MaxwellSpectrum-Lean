import PulseStep

/-! Four horizontal segments connect any two spatial fibres separated by a sufficiently short translation, with the true density in both integrals. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


def pulseArc (J : Coord n → ℝ≥0∞) (y b : Coord n) :=
  ∫⁻ s in Set.Icc (0:ℝ) 1, J (y+s • b)

def pulseRoute (J : Coord n → ℝ≥0∞) (y b : Coord n) :=
  4 * pulseFee n * (J y + pulseArc J y b + (J (y+b) + pulseArc J y b))

theorem pulse_turn (hn : 3 ≤ n) {t R K u : ℝ} (H : PulseWindow n t R K u)
    (hv : speed n t ≤ 1) (hu : u ≤ 1/2) {f : Full n → ℝ} (hf : testClass f)
    (e y : Coord n) {b : Coord n} {c : ℝ} (hc : driftControl b c) (hb : ‖b‖ ≤ u/16)
    {w : Space n} (hw : ‖w‖ ≤ u) :
    pulseWalk f (pulseStart hn t R e y) (y,w) (y+b,w) ≤
      pulseFee n * pulseArc (pulseJ hn f t e) y b := by
  have h := pulse_step hn H hv hu hf e y (y,w) (b,0) (fun s hs => by
    simp only [sub_add_cancel_left,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans hb)
    (by simpa using hw) (fun _ _ => steer_angle _ hc.2.2.1 hc.2.2.2.2.1)
  rw [show ((y,w) : Cover n)+(b,0) = (y+b,w) by simp] at h
  exact h

theorem pulse_move (hn : 3 ≤ n) {t R K u : ℝ} (H : PulseWindow n t R K u)
    (hv : speed n t ≤ 1) (hu : u ≤ 1/2) {f : Full n → ℝ} (hf : testClass f)
    (e y : Coord n) {z : Coord n} (hz : ‖y-z‖ ≤ u/16)
    {w : Space n} (hw : ‖w‖ ≤ u/4) {a : Coord n} (ha : ∀ i, |a i| ≤ u/4) :
    pulseWalk f (pulseStart hn t R e y) (z,w) (z,w+field (0,a) z) ≤
      pulseFee n * pulseJ hn f t e z := by
  have hx : ‖w‖ + ‖field (0,a) z‖ ≤ u := by linarith [drift_field_le z H.width ha,H.width]
  have h := pulse_step hn H hv hu hf e y (z,w) (0,field (0,a) z) (fun _ _ => by simpa using hz) hx
    (fun q s => by
      have hh : Steerable ((z,q+w)+s • ((0,field (0,a) z) : Cover n))
          (0,field (0,a) (((z,q+w)+s • ((0,field (0,a) z) : Cover n)).1)) :=
        steer_space _ (fun i => (ha i).trans (by linarith))
      simpa using hh)
  simpa using h

theorem pulse_route (hn : 3 ≤ n) {t R K u : ℝ} (H : PulseWindow n t R K u)
    (hv : speed n t ≤ 1) (hu : u ≤ 1/2) {f : Full n → ℝ} (hf : testClass f)
    (e y : Coord n) {b : Coord n} {c : ℝ} (hc : driftControl b c) (hb : ‖b‖ ≤ u/16)
    {d : Space n} (hd : ‖d‖ ≤ 2*(c*u)) :
    pulseWalk f (pulseStart hn t R e y) (y,0) (y,d) ≤ pulseRoute (pulseJ hn f t e) y b := by
  have h := hc.2.2.2.2.2
  have hw := H.width
  obtain ⟨hA,hB⟩ := steer_bound H.width hc.1 y b h hd
  have he := steer_exact y b d (fun i => abs_pos.mp
    ((show 0 < 16*c by have := hc.1; positivity).trans_le (h i)))
  let A := field (0,steerA y b d) y
  have hu' : c*u ≤ u/4 := by nlinarith [mul_le_mul_of_nonneg_right hc.2.1 H.width.le]
  have h₁ := pulse_move hn H hv hu hf e y (z := y) (by simp; linarith [H.width]) (w := 0) (by simp; linarith [H.width]) hA
  rw [zero_add] at h₁
  have h₂ := pulse_turn hn H hv hu hf e y hc hb (w := A) (by have hx : ‖A‖ ≤ u/4 := drift_field_le y H.width hA; linarith)
  have h₃ := pulse_move hn H hv hu hf e y (z := y+b) (by simpa using hb) (drift_field_le y H.width hA) hB
  rw [he] at h₃
  have h₄ := pulse_turn hn H hv hu hf e y hc hb (w := d) (by linarith)
  rw [pulseWalk_flip] at h₄
  have hL := (pulseWalk_triangle hn hf (pulseStart hn t R e y) (y,0) (y,A) (y+b,A)).trans
    (add_le_add (mul_le_mul_left' h₁ _) (mul_le_mul_left' h₂ _))
  have hR := (pulseWalk_triangle hn hf (pulseStart hn t R e y) (y+b,A) (y+b,d) (y,d)).trans
    (add_le_add (mul_le_mul_left' h₃ _) (mul_le_mul_left' h₄ _))
  refine (pulseWalk_triangle hn hf (pulseStart hn t R e y) (y,0) (y+b,A) (y,d)).trans
    ((add_le_add (mul_le_mul_left' hL _) (mul_le_mul_left' hR _)).trans (le_of_eq ?_))
  unfold pulseRoute
  ring

end Roots
end MaxwellNetwork
