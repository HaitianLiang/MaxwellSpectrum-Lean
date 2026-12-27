import DiffSeries

/-! The explicit conditional distribution is setwise continuous in the lifted terminal point. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


def numer (hn : 3 ≤ n) (t : ℝ) (x b : Cover n) :=
  ∑' k : Shift n, radial t (b.1-x.1+shift k) *
    profile hn t x.1 (leg x.1 b.1 k) (b.2-x.2)

theorem density_eq (hn : 3 ≤ n) (t : ℝ) (x b : Cover n) :
    density hn t x b = numer hn t x b / wrapped t b.1 := by
  have hg (k) : b.1 - x.1 + shift k = leg x.1 b.1 k := by unfold leg; abel
  simp only [density,refold,numer,hg,div_eq_mul_inv,← mul_assoc,ENNReal.tsum_mul_right]

theorem contin_apply {X Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Z] {F : Coord n → Space n → Z} {a : X → Coord n} {b : X → Space n}
    (hc : Continuous (fun z : Cover n => F z.1 z.2)) (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun x => F (a x) (b x)) :=
  hc.comp (ha.prodMk hb)

theorem numer_continuous (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t) (x : Cover n) :
    Continuous (numer hn t x) := by
  let F := fun k : Shift n => fun b : Cover n => profile hn t x.1 (leg x.1 b.1 k) (b.2-x.2)
  let c := fun b : Cover n => b.1 - x.1
  have hc : Continuous c := continuous_fst.sub continuous_const
  have hf (k) : Continuous (F k) :=
    contin_apply (F := profile hn t x.1) (a := fun b : Cover n => leg x.1 b.1 k)
      (b := fun b : Cover n => b.2-x.2) (profile_continuous hn ht x.1)
      (continuous_fst.add continuous_const) (continuous_snd.sub continuous_const)
  exact gaussian_series ht hc hf (ceiling_finite n t) (fun k b =>
    profile_bound hn ht x.1 (leg x.1 b.1 k) (b.2-x.2))

theorem density_continuous (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t) (x : Cover n) :
    Continuous (density hn t x) := by
  have hw : Continuous (fun z : Cover n => wrapped t z.1) :=
    (wrapped_continuous ht).comp continuous_fst
  rw [show density hn t x = _ from funext (density_eq hn t x)]
  refine continuous_iff_continuousAt.mpr fun b => ?_
  exact ENNReal.Tendsto.div (numer_continuous hn ht x).continuousAt
    (.inr (wrapped_range ht b.1).1.ne') hw.continuousAt (.inl (wrapped_range ht b.1).2.ne)

theorem upper_continuous {t : ℝ} (ht : 0 < t) :
    Continuous (upper (n := n) t) := by
  refine continuous_iff_continuousAt.mpr fun b => ?_
  have hu := wrapped_range ht b
  have hd : ceiling n t / wrapped t b < ⊤ :=
    ENNReal.div_lt_top (ceiling_finite _ _).ne hu.1.ne'
  exact ENNReal.Tendsto.mul tendsto_const_nhds (.inr hd.ne)
    (ENNReal.Tendsto.div tendsto_const_nhds (.inr hu.1.ne')
      (wrapped_continuous ht).continuousAt (.inl hu.2.ne))
    (.inr (ENNReal.pow_lt_top ENNReal.ofReal_lt_top).ne)

theorem likelihood_lift (hn : 3 ≤ n) (t : ℝ) (b : Cover n) (x : State n) :
    likelihood hn t (quotientPoint b) x = density hn t (liftState hn x.val) b :=
  density_end hn t _ (liftState_spec hn _)

theorem integrated_continuous (m : Measure (State n)) [IsFiniteMeasure m]
    (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t) :
    Continuous (fun b : Cover n => ∫⁻ x, likelihood hn t (quotientPoint b) x ∂m) := by
  refine continuous_iff_continuousAt.mpr fun b => ?_
  obtain ⟨C,hC,hf⟩ := exists_between (upper_finite ht b.1)
  refine tendsto_lintegral_filter_of_dominated_convergence (μ := m) (l := 𝓝 b)
    (F := fun z : Cover n => likelihood hn t (quotientPoint z))
    (f := likelihood hn t (quotientPoint b)) (fun _ => C)
    (Eventually.of_forall fun _ => likelihood_meas _ _ _) ?_ ?_ ?_
  · have hc : Continuous (fun z : Cover n => upper t z.1) :=
      (upper_continuous ht).comp continuous_fst
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hC)] with z hz
    refine Eventually.of_forall fun x => ?_
    rw [likelihood_lift]
    exact (density_bound hn ht _ _).trans hz.le
  · rw [lintegral_const]
    exact ENNReal.mul_ne_top hf.ne (measure_ne_top _ _)
  refine Eventually.of_forall fun x => ?_
  simp only [likelihood_lift]
  exact (density_continuous hn ht _).continuousAt

theorem posterior_continuous (m : Measure (State n)) [IsProbabilityMeasure m]
    (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t) {S : Set (State n)} (hs : MeasurableSet S) :
    Continuous (fun b : Cover n => posterior m hn t (quotientPoint b) S) := by
  have he (b : Cover n) : posterior m hn t (quotientPoint b) S =
      (∫⁻ x in S, likelihood hn t (quotientPoint b) x ∂m) / evidence m hn t (quotientPoint b) := by
    change m.withDensity (fun x => likelihood hn t (quotientPoint b) x /
      evidence m hn t (quotientPoint b)) S = _
    rw [withDensity_apply _ hs]
    simp only [div_eq_mul_inv]
    rw [lintegral_mul_const _ (likelihood_meas hn t _)]
  simp_rw [he]
  refine continuous_iff_continuousAt.mpr fun b => ?_
  have h := evidence_range m hn ht (quotientPoint b)
  exact ENNReal.Tendsto.div (integrated_continuous (m.restrict S) hn ht).continuousAt
    (.inr h.1.ne') (integrated_continuous m hn ht).continuousAt (.inl h.2.ne)

end Roots
end MaxwellNetwork
