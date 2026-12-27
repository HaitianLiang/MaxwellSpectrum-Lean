import PulseProfile

/-! Integrated cost of one short horizontal segment in a ball. The position of the ball in each spatial fibre can vary with the angular lift. -/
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

def pulseWalk (f : Full n → ℝ) (μ : Measure (Space n)) (x y : Cover n) :=
  ∫⁻ q, driftDelta f (x.1,q+x.2) (y.1,q+y.2) ∂μ

theorem pulseWalk_triangle (hn : 3 ≤ n) {f : Full n → ℝ} (hf : testClass f)
    (r : Measure (Space n)) (x y z : Cover n) :
    pulseWalk f r x z ≤ 2 * pulseWalk f r x y + 2 * pulseWalk f r y z := by
  have hm (w : Cover n) : Measurable (fun q : Space n => f (quotientPoint (w.1,q+w.2))) :=
    (full_test_meas hn hf).comp ((measurable_const (a := project w.1)).prodMk ((measurable_id (α := Space n)).add_const w.2))
  have h : Measurable (fun q : Space n => driftDelta f (x.1,q+x.2) (y.1,q+y.2)) :=
    (((hm x).sub (hm y)).pow_const (2:ℕ)).ennreal_ofReal
  unfold pulseWalk
  rw [← lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞) ≠ ⊤),
    ← lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞) ≠ ⊤),
    ← lintegral_add_left (measurable_const.mul h)]
  exact lintegral_mono fun q => wind_triangle (f (quotientPoint (x.1,q+x.2)))
    (f (quotientPoint (y.1,q+y.2))) (f (quotientPoint (z.1,q+z.2)))

theorem pulseWalk_flip (f : Full n → ℝ) (r : Measure (Space n)) (x y : Cover n) :
    pulseWalk f r x y = pulseWalk f r y x :=
  lintegral_congr fun _ => congrArg ENNReal.ofReal (sub_sq_comm _ _)


def pulseStart (hn : 3 ≤ n) (t R : ℝ) (b y : Coord n) :=
  (volume.restrict (ball (0:Space n) (R/2))).withDensity (pulsePair hn t b y)

def pulseJ (hn : 3 ≤ n) (f : Full n → ℝ) (t : ℝ) (b y : Coord n) :=
  ∫⁻ q, pulsePair hn t b y q * driftFee hn f (quotientPoint (y,q))

theorem pulseJ_meas (hn : 3 ≤ n) {f : Full n → ℝ} (hf : testClass f) (t : ℝ) (b : Coord n) :
    Measurable (pulseJ hn f t b) :=
  ((pulsePair_meas hn t b).mul ((driftFee_meas hn hf).comp
    ((project_meas.comp measurable_fst).prodMk measurable_snd))).lintegral_prod_right'

theorem pulse_slide (hn : 3 ≤ n) {t R K u : ℝ} (H : PulseWindow n t R K u)
    (hv : speed n t ≤ 1) (hu : u ≤ 1/2) {f : Full n → ℝ} (hf : testClass f)
    (b y : Coord n) {z : Coord n} (hz : ‖y-z‖ ≤ u/16) {w : Space n} (hw : ‖w‖ ≤ u) :
    (∫⁻ q, driftFee hn f (quotientPoint (z,q+w)) ∂pulseStart hn t R b y) ≤
      pulseFactor n * pulseJ hn f t b z := by
  have hm (v : Coord n) : Measurable (pulsePair hn t b v) :=
    joint_apply (F := pulsePair hn t b) (pulsePair_meas hn t b) measurable_const measurable_id
  let g (q : Space n) := driftFee hn f (quotientPoint (z,q))
  have hg : Measurable g := (driftFee_meas hn hf).comp ((measurable_const (a := project z)).prodMk (measurable_id (α := Space n)))
  have hg' : Measurable (fun q => g (q+w)) := hg.comp (measurable_id.add_const w)
  change (∫⁻ q, g (q+w) ∂pulseStart hn t R b y) ≤ pulseFactor n * ∫⁻ q, pulsePair hn t b z q * g q
  rw [pulseStart,lintegral_withDensity_eq_lintegral_mul _ (hm y) hg',
    ← lintegral_const_mul _ ((hm z).mul hg),← lintegral_add_right_eq_self
      (fun q => pulseFactor n * (pulsePair hn t b z q * g q)) w]
  refine le_trans (setLIntegral_mono' measurableSet_ball (g := fun q =>
    pulseFactor n * (pulsePair hn t b z (q+w) * g (q+w))) fun q hq => ?_) (setLIntegral_le_lintegral _ _)
  rw [mem_ball,dist_zero_right] at hq
  have hr := H.radius
  have hh : ‖q+w‖ ≤ R := by linarith [norm_add_le q w]
  have hd : ‖q-(q+w)‖ ≤ u := by simpa using hw
  simp only [Pi.mul_apply,← mul_assoc]
  exact mul_le_mul_right' (pulse_pair hn H hv b hz (by linarith) hh hd) _

def pulseFee (n : ℕ) := 3 * driftDim n * pulseFactor n

theorem pulse_step (hn : 3 ≤ n) {t R K u : ℝ} (H : PulseWindow n t R K u)
    (hv : speed n t ≤ 1) (hu : u ≤ 1/2) {f : Full n → ℝ} (hf : testClass f)
    (b y : Coord n) (z v : Cover n)
    (hz : ∀ s ∈ Set.Icc (0:ℝ) 1, ‖y-(z.1+s • v.1)‖ ≤ u/16)
    (hw : ‖z.2‖ + ‖v.2‖ ≤ u)
    (hx : ∀ (q : Space n) (s : ℝ), Steerable ((z.1,q+z.2)+s • v) v) :
    pulseWalk f (pulseStart hn t R b y) z (z+v) ≤ pulseFee n *
      ∫⁻ s in Set.Icc (0:ℝ) 1, pulseJ hn f t b (z.1+s • v.1) := by
  letI : SFinite (pulseStart hn t R b y) := by unfold pulseStart; infer_instance
  let F (q : Space n) (s : ℝ) := driftFee hn f (quotientPoint ((z.1,q+z.2)+s • v))
  have hm : Measurable (Function.uncurry F) := by
    have h : Measurable (fun p : Space n × ℝ => (z.1,p.1+z.2)+p.2 • v) := by fun_prop
    exact (driftFee_meas hn hf).comp ((project_meas.comp h.fst).prodMk h.snd)
  have hh := lintegral_mono (μ := pulseStart hn t R b y)
    (fun q => drift_jump hn hf (z.1,q+z.2) v (hx q))
  have he (q : Space n) : (z.1,q+z.2)+v = ((z+v).1,q+(z+v).2) := by
    ext <;> simp [add_assoc]
  simp_rw [he] at hh
  rw [lintegral_const_mul' _ _ (show 3 * driftDim n ≠ ⊤ from
    (ENNReal.mul_lt_top (by norm_num) (by simp [driftDim])).ne),
    lintegral_lintegral_swap hm.aemeasurable] at hh
  have hj : Measurable (fun s : ℝ => pulseJ hn f t b (z.1+s • v.1)) :=
    (pulseJ_meas hn hf _ _).comp (by fun_prop)
  rw [pulseFee,mul_assoc,← lintegral_const_mul _ hj]
  refine hh.trans (mul_le_mul_left' (setLIntegral_mono' measurableSet_Icc fun s hs => ?_) _)
  have h : ‖z.2+s • v.2‖ ≤ u := by
    have h' : ‖s • v.2‖ ≤ ‖v.2‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hs.2
    linarith [norm_add_le z.2 (s • v.2)]
  refine le_trans (le_of_eq ?_) (pulse_slide hn H hv hu hf b y (hz s hs) h)
  refine lintegral_congr fun q => ?_
  simp [F,quotientPoint,add_assoc]

end Roots
end MaxwellNetwork
