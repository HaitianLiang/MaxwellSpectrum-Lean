import DiffSupport

/-! The joint law of a prior point and a fresh independent step. The exact event formula and positivity of every projected ball. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


open Metric
variable (m : Measure (State n)) [IsProbabilityMeasure m]

def pairSample (hn : 3 ≤ n) (t : ℝ) (z : State n × Seeds n) : State n × Full n :=
  (z.1,(move hn t z.1 z.2).val)

theorem pairSample_meas (hn : 3 ≤ n) (t : ℝ) : Measurable (pairSample hn t) :=
  measurable_fst.prodMk (measurable_subtype_coe.comp (move_joint hn t))

def experiment (hn : 3 ≤ n) (t : ℝ) : Measure (State n × Full n) :=
  (m.prod (sourceLaw n)).map (pairSample hn t)

def terminal (hn : 3 ≤ n) (t : ℝ) := (experiment m hn t).map Prod.snd

instance experiment_prob (hn : 3 ≤ n) (t : ℝ) : IsProbabilityMeasure (experiment m hn t) :=
  isProbabilityMeasure_map (pairSample_meas _ _).aemeasurable

instance terminal_prob (hn : 3 ≤ n) (t : ℝ) : IsProbabilityMeasure (terminal m hn t) :=
  isProbabilityMeasure_map measurable_snd.aemeasurable

omit [IsProbabilityMeasure m] in
theorem experiment_test (hn : 3 ≤ n) (t : ℝ)
    {F : State n × Full n → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ z, F z ∂experiment m hn t) = ∫⁻ x, ∫⁻ b, F (x,b.val) ∂walk hn t x ∂m := by
  rw [experiment,lintegral_map hf (pairSample_meas hn t),
    lintegral_prod (fun z => F (pairSample hn t z)) (hf.comp (pairSample_meas hn t)).aemeasurable]
  apply lintegral_congr
  intro x
  have hg : Measurable (fun b : State n => F (x,b.val)) :=
    hf.comp (measurable_const.prodMk measurable_subtype_coe)
  exact (lintegral_map (μ := sourceLaw n) hg (move_meas hn t x)).symm

omit [IsProbabilityMeasure m] in
theorem terminal_test (hn : 3 ≤ n) (t : ℝ) {g : Full n → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ b, g b ∂terminal m hn t) = ∫⁻ x, ∫⁻ b, g b.val ∂walk hn t x ∂m := by
  rw [terminal,lintegral_map hg measurable_snd]
  exact experiment_test m hn t (F := fun z => g z.2) (hg.comp measurable_snd)

theorem tube_pos (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t) (b : Cover n) (hb : ∑ i, b.1 i = 0)
    {r : ℝ} (hr : 0 < r) : 0 < (terminal m hn t).real (tube b r) := by
  let g := (tube b r).indicator (fun _ => (1:ℝ≥0∞))
  have hg : Measurable g := measurable_const.indicator (tube_meas hn b r)
  have h := (terminal_test m hn t hg).trans (endpoint_marginal m hn ht hg)
  have he : (∫⁻ z, g z ∂terminal m hn t) = terminal m hn t (tube b r) := by
    unfold g
    rw [lintegral_indicator (tube_meas hn b r)]
    simp
  have hm : Measurable (fun z => evidence m hn t (quotientPoint z) * g (quotientPoint z)) :=
    ((evidence_meas m hn t).comp quotient_meas).mul (hg.comp quotient_meas)
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  apply ne_of_gt
  rw [← he,h,lintegral_pos_iff_support hm]
  apply (reference_pos ht b hb hr).trans_le
  apply measure_mono
  intro z hz
  change quotientPoint z ∈ tube b r at hz
  change evidence m hn t (quotientPoint z) * g (quotientPoint z) ≠ 0
  rw [show g (quotientPoint z) = 1 from Set.indicator_of_mem hz _,mul_one]
  exact (evidence_range m hn ht _).1.ne'

theorem event_identity (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t)
    {S : Set (State n)} {U : Set (Full n)} (hs : MeasurableSet S) (hu : MeasurableSet U) :
    (experiment m hn t).real (S ×ˢ U) = ∫ b in U, (posterior m hn t b).real S ∂terminal m hn t := by
  let F := (S ×ˢ U).indicator (fun _ => (1:ℝ≥0∞))
  have hf : Measurable F := measurable_const.indicator (hs.prod hu)
  have he := (experiment_test m hn t hf).trans (condition_identity m hn ht hf)
  have ha : Measurable (fun b => posterior m hn t b S) :=
    (Measure.measurable_coe hs).comp (posterior m hn t).measurable
  have h (b : Full n) : (∫⁻ x, F (x,b) ∂posterior m hn t b) =
      U.indicator (fun z => posterior m hn t z S) b := by
    by_cases hb : b ∈ U
    · have hx : (fun x => F (x,b)) = S.indicator (fun _ => (1:ℝ≥0∞)) := by
        funext x
        by_cases hxs : x ∈ S
        · exact (Set.indicator_of_mem (show (x,b) ∈ S ×ˢ U from ⟨hxs,hb⟩) _).trans
            (Set.indicator_of_mem hxs (fun _ => (1:ℝ≥0∞))).symm
        simp [F,Set.indicator,hxs,show (x,b) ∉ S ×ˢ U from fun h => hxs h.1]
      rw [hx,lintegral_indicator hs,Set.indicator_of_mem hb]
      simp
    simp [F,Set.indicator,Set.mem_prod,hb]
  simp_rw [h] at he
  have h' := he.trans (terminal_test m hn t (ha.indicator hu)).symm
  have hk : experiment m hn t (S ×ˢ U) = ∫⁻ b in U, posterior m hn t b S ∂terminal m hn t := by
    simpa [F,lintegral_indicator (hs.prod hu),lintegral_indicator hu] using h'
  haveI := posterior_probability m hn ht
  have hh (b : Full n) : posterior m hn t b S < ⊤ := measure_lt_top _ _
  simp only [measureReal_def,hk,integral_toReal ha.aemeasurable (Eventually.of_forall hh)]

end Roots
end MaxwellNetwork
