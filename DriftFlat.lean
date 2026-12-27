import DriftCompact

/-! The full two-point spatial oscillation on the small ball under the product reference measure. The displacement radius and the original normalized angular marginal are explicit. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


open Metric

def driftSquare (f : Full n → ℝ) (a : Torus n) (q w : Space n) :=
  ENNReal.ofReal ((f (a,q)-f (a,w))^2)

def driftLocal (f : Full n → ℝ) (r : ℝ) (z : Full n) :=
  ∫⁻ w in ball (0:Space n) r, driftSquare f z.1 z.2 w

def driftFlat (hn : 3 ≤ n) (T r : ℝ) (f : Full n → ℝ) :=
  windObservable hn T (windPatch r (driftLocal f r))

theorem driftLocal_meas (hn : 3 ≤ n) {f : Full n → ℝ} (hf : testClass f) (r : ℝ) :
    Measurable (driftLocal f r) := by
  have h := full_test_meas hn hf
  have h' : Measurable (fun p : Full n × Space n => driftSquare f p.1.1 p.1.2 p.2) :=
    ((((h.comp measurable_fst).sub (h.comp (measurable_fst.fst.prodMk measurable_snd))).pow_const
      (2:ℕ)).ennreal_ofReal)
  exact h'.lintegral_prod_right'

theorem driftLocal_move {r : ℝ} (f : Full n → ℝ) (a : Torus n) {q : Space n}
    (hq : q ∈ ball 0 r) : driftLocal f r (a,q) ≤
    ∫⁻ d in ball (0:Space n) (2*r), driftSquare f a q (q+d) := by
  change (∫⁻ w in ball (0:Space n) r, driftSquare f a q w) ≤ _
  rw [← lintegral_indicator measurableSet_ball,← lintegral_add_left_eq_self _ q,
    ← lintegral_indicator measurableSet_ball]
  refine lintegral_mono fun d => ?_
  by_cases h : q+d ∈ ball 0 r
  · have hd : d ∈ ball 0 (2*r) := by
      rw [mem_ball,dist_zero_right] at h hq ⊢
      have he := norm_sub_le (q+d) q
      rw [add_sub_cancel_left] at he
      linarith
    rw [Set.indicator_of_mem h,Set.indicator_of_mem hd]
  simp [Set.indicator_of_not_mem h]

theorem driftPatch_move (hn : 3 ≤ n) {f : Full n → ℝ} (hf : testClass f)
    (r : ℝ) (a : Torus n) :
    windPatch r (driftLocal f r) a ≤ ∫⁻ d in ball 0 (2*r), driftCost f r d a := by
  have h := full_test_meas hn hf
  have hm : Measurable (fun p : Space n × Space n => driftSquare f a p.1 (p.1+p.2)) :=
    ((((h.comp (measurable_const.prodMk measurable_fst)).sub
      (h.comp (measurable_const.prodMk (measurable_fst.add measurable_snd)))).pow_const
      (2:ℕ)).ennreal_ofReal)
  refine le_trans (setLIntegral_mono' measurableSet_ball
    (fun q hq => driftLocal_move f a hq)) ?_
  exact (lintegral_lintegral_swap (f := fun q d => driftSquare f a q (q+d)) hm.aemeasurable).le

def driftFlatConst (n : ℕ) := driftConst n * windVolume n

theorem driftCost_joint (hn : 3 ≤ n) {f : Full n → ℝ} (hf : testClass f) (r : ℝ) :
    Measurable (fun p : State n × Space n => driftCost f r p.2 p.1.val.1) := by
  have h := full_test_meas hn hf
  have hm : Measurable (fun p : (State n × Space n) × Space n =>
      driftSquare f p.1.1.val.1 p.2 (p.2+p.1.2)) := by
    have ha : Measurable (fun p : (State n × Space n) × Space n => p.1.1.val.1) :=
      measurable_subtype_coe.fst.comp measurable_fst.fst
    exact ((((h.comp (ha.prodMk measurable_snd)).sub
      (h.comp (ha.prodMk (measurable_snd.add measurable_fst.snd)))).pow_const (2:ℕ)).ennreal_ofReal)
  have hh : Measurable (fun p : State n × Space n => driftCost f r p.2 p.1.val.1) :=
    hm.lintegral_prod_right'
  exact hh

theorem drift_flat_aux (hn : 3 ≤ n) {T : ℝ} (ht : 0 < T) {f : Full n → ℝ}
    (hf : testClass f) (r : ℝ) :
    driftFlat hn T r f ≤ ∫⁻ d in ball 0 (2*r), windObservable hn T (driftCost f r d) := by
  haveI := maxwell_probability hn ht
  let F (x : State n) (d : Space n) := driftCost f r d x.val.1
  have hm : Measurable (Function.uncurry F) := driftCost_joint hn hf r
  have he := lintegral_lintegral_swap (μ := maxwellMeasure hn T)
    (ν := volume.restrict (ball (0:Space n) (2*r))) (f := F) hm.aemeasurable
  refine le_trans ?_ he.le
  exact lintegral_mono fun x => driftPatch_move hn hf r x.val.1

theorem drift_flat (hn : 3 ≤ n) {T c : ℝ} (ht : 0 < T) (hu : T/2 ≤ 1)
    (hv : speed n (T/2) ≤ 1) {b : Coord n} (hc : driftControl b c)
    {f : Full n → ℝ} (hf : testClass f) :
    driftFlat hn T (c*(T/2)) f ≤ driftFlatConst n *
      (driftToll (T/2) * ENNReal.ofReal (physicalEnergy hn T f)) := by
  let r := c*(T/2)
  let B := driftToll (T/2) * ENNReal.ofReal (physicalEnergy hn T f)
  have h (d : Space n) (hd : d ∈ ball 0 (2*r)) :
      windObservable hn T (driftCost f r d) ≤ driftConst n * B := by
    rw [mem_ball,dist_zero_right] at hd
    exact drift_compact hn ht hu hv hc hf hd.le
  have hv' : volume (ball (0:Space n) (2*r)) ≤ windVolume n := by
    have hr := mul_le_mul_of_nonneg_left hu hc.1.le
    exact measure_mono (ball_subset_ball (by unfold r; linarith [hc.2.1]))
  have he := setLIntegral_mono' (μ := volume) measurableSet_ball
    (f := fun d => windObservable hn T (driftCost f r d)) (g := fun _ => driftConst n * B) h
  rw [setLIntegral_const] at he
  refine (drift_flat_aux hn ht hf r).trans (he.trans ?_)
  change driftConst n * B * volume _ ≤ (driftConst n * windVolume n) * B
  rw [mul_right_comm (driftConst n) B]
  exact mul_le_mul_right' (mul_le_mul_left' hv' _) _

end Roots
end MaxwellNetwork
