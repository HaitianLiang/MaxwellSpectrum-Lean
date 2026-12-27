import DriftSegment

/-! Four horizontal pieces suffice for an arbitrary spatial translation at fixed angle, on a fixed multiple of the short spatial scale. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


open Metric

theorem driftPair_triangle (hn : 3 ≤ n) {f : Full n → ℝ} (hf : testClass f)
    (r : ℝ) (x y z : Cover n) :
    driftPair f r x z ≤ 2 * driftPair f r x y + 2 * driftPair f r y z := by
  have hm (w : Cover n) : Measurable (fun q : Space n => f (quotientPoint (w.1,q+w.2))) :=
    (full_test_meas hn hf).comp ((measurable_const (a := project w.1)).prodMk ((measurable_id (α := Space n)).add_const w.2))
  have h : Measurable (fun q : Space n => driftDelta f (x.1,q+x.2) (y.1,q+y.2)) :=
    (((hm x).sub (hm y)).pow_const (2:ℕ)).ennreal_ofReal
  unfold driftPair
  rw [← lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞) ≠ ⊤),
    ← lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞) ≠ ⊤),
    ← lintegral_add_left (measurable_const.mul h)]
  exact lintegral_mono fun q => wind_triangle (f (quotientPoint (x.1,q+x.2)))
    (f (quotientPoint (y.1,q+y.2))) (f (quotientPoint (z.1,q+z.2)))

theorem driftPair_flip (f : Full n → ℝ) (r : ℝ) (x y : Cover n) :
    driftPair f r x y = driftPair f r y x :=
  lintegral_congr fun _ => congrArg ENNReal.ofReal (sub_sq_comm _ _)

def driftArc (hn : 3 ≤ n) (f : Full n → ℝ) (t : ℝ) (y b : Coord n) :=
  ∫⁻ s in Set.Icc (0:ℝ) 1, driftJ hn f t (y+s • b)

theorem drift_angular (hn : 3 ≤ n) {f : Full n → ℝ} (hf : testClass f)
    {t c : ℝ} {b : Coord n} (hc : driftControl b c) (y : Coord n)
    {w : Space n} (hw : c*t + ‖w‖ ≤ t) :
    driftPair f (c*t) (y,w) (y+b,w) ≤ 3 * driftDim n * driftArc hn f t y b := by
  have h := drift_segment hn hf (y,w) (b,0) (r := c*t) (t := t) (by simpa using hw)
    (fun _ _ => steer_angle _ hc.2.2.1 hc.2.2.2.2.1)
  rw [show ((y,w) : Cover n)+(b,0) = (y+b,w) by simp] at h
  exact h

theorem drift_field_le (y : Coord n) {a : Coord n} {t : ℝ} (ht : 0 < t)
    (ha : ∀ i, |a i| ≤ t/4) : ‖field (0,a) y‖ ≤ t/4 := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  simp only [field,Prod.norm_def,Real.norm_eq_abs,abs_mul,max_le_iff]
  exact ⟨(mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans (ha i),
    (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans (ha i)⟩

theorem drift_move (hn : 3 ≤ n) {f : Full n → ℝ} (hf : testClass f)
    {t c : ℝ} (ht : 0 < t) (hu : t ≤ 1) (hc : c ≤ 1/4) (y : Coord n)
    {w : Space n} (hw : ‖w‖ ≤ t/4) {a : Coord n} (ha : ∀ i, |a i| ≤ t/4) :
    driftPair f (c*t) (y,w) (y,w+field (0,a) y) ≤ 3 * driftDim n * driftJ hn f t y := by
  have he : c*t + (‖w‖ + ‖field (0,a) y‖) ≤ t := by
    nlinarith [drift_field_le y ht ha,mul_le_mul_of_nonneg_right hc ht.le]
  have h := drift_segment hn hf (y,w) (0,field (0,a) y) he (fun q s => by
    have hv : Steerable ((y,q+w)+s • ((0,field (0,a) y) : Cover n))
        (0,field (0,a) (((y,q+w)+s • ((0,field (0,a) y) : Cover n)).1)) :=
      steer_space _ (fun i => (ha i).trans (by linarith))
    simpa using hv)
  simpa using h

def driftPrice (hn : 3 ≤ n) (f : Full n → ℝ) (t : ℝ) (y b : Coord n) :=
  4 * (3 * driftDim n) * (driftJ hn f t y + driftArc hn f t y b +
    (driftJ hn f t (y+b) + driftArc hn f t y b))

theorem drift_route (hn : 3 ≤ n) {f : Full n → ℝ} (hf : testClass f)
    {t c : ℝ} (ht : 0 < t) (hu : t ≤ 1) {b : Coord n} (hc : driftControl b c)
    (y : Coord n) {d : Space n} (hd : ‖d‖ ≤ 2*(c*t)) :
    driftPair f (c*t) (y,0) (y,d) ≤ driftPrice hn f t y b := by
  have h := hc.2.2.2.2.2
  obtain ⟨hA,hB⟩ := steer_bound ht hc.1 y b h hd
  have he := steer_exact y b d (fun i => abs_pos.mp
    ((show 0 < 16*c by have := hc.1; positivity).trans_le (h i)))
  let A := field (0,steerA y b d) y
  have hu' : c*t ≤ t/4 := by nlinarith [mul_le_mul_of_nonneg_right hc.2.1 ht.le]
  have h₁ := drift_move hn hf ht hu hc.2.1 y (w := 0) (by simp; positivity) hA
  rw [zero_add] at h₁
  have h₂ := drift_angular hn hf (t := t) hc y (w := A) (by have hx : ‖A‖ ≤ t/4 := drift_field_le y ht hA; linarith)
  have h₃ := drift_move hn hf ht hu hc.2.1 (y+b) (drift_field_le y ht hA) hB
  rw [he] at h₃
  have h₄ := drift_angular hn hf (t := t) hc y (w := d) (by linarith)
  rw [driftPair_flip] at h₄
  have hL := (driftPair_triangle hn hf (c*t) (y,0) (y,A) (y+b,A)).trans
    (add_le_add (mul_le_mul_left' h₁ _) (mul_le_mul_left' h₂ _))
  have hR := (driftPair_triangle hn hf (c*t) (y+b,A) (y+b,d) (y,d)).trans
    (add_le_add (mul_le_mul_left' h₃ _) (mul_le_mul_left' h₄ _))
  refine (driftPair_triangle hn hf (c*t) (y,0) (y+b,A) (y,d)).trans
    ((add_le_add (mul_le_mul_left' hL _) (mul_le_mul_left' hR _)).trans (le_of_eq ?_))
  unfold driftPrice
  ring

end Roots
end MaxwellNetwork
