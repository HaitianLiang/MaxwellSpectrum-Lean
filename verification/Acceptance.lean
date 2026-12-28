import AngularTheorem
import SignalHeat

/-! Check uniqueness of the pinned law and test the inequality with that law.
Only the public result from ArcPinned is needed for the estimates. -/

open Filter Real Set MeasureTheory Finset
open scoped Topology ContDiff
open MaxwellNetwork MaxwellNetwork.Roots BridgeSpectrum

example {n : ℕ} (hn : 3 ≤ n) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, ∃ rate : ℝ, 0 < rate ∧
      ∀ i : Fin n, ∃! μ : Measure (State n),
        IsProbabilityMeasure μ ∧
        (∀ S : Set (State n), MeasurableSet S →
          Tendsto (fun r =>
            (experiment (prior hn T) hn (T/2)).real (S ×ˢ tube (ray i, 0) r) /
            (terminal (prior hn T) hn (T/2)).real (tube (ray i, 0) r))
            (𝓝[>] 0) (𝓝 (μ.real S))) ∧
        IsGreatest {s : ℝ | ∀ f : Full n → ℝ,
          (ContDiff ℝ ∞ (f ∘ quotientPoint) ∧ ∃ R : ℝ, 0 < R ∧
            ∀ x : Full n, R ≤ ‖x.2‖ → f x = 0) →
          s * (∫ x, (f x.val - ∫ y, f y.val ∂μ)^2 ∂μ) ≤
            ∑ u : Dir n, ∫ x, (deriv (fun a => f (curve hn x u a)) 0)^2 ∂μ} rate := by
  obtain ⟨hpin,hE,_⟩ := maxwell_pinned_end_to_end hn
  filter_upwards [self_mem_nhdsWithin,hE] with T ht h
  obtain ⟨hprob,hl⟩ := hpin T ht
  refine ⟨physicalGap hn T,h.1,fun i => ⟨maxwellMeasure hn T,⟨hprob,(hl i).2,h.2.1⟩,?_⟩⟩
  rintro μ ⟨hp,hμ,_⟩
  ext S hS
  haveI : IsProbabilityMeasure μ := hp
  haveI : IsProbabilityMeasure (maxwellMeasure hn T) := hprob
  have hz : μ.real S = (maxwellMeasure hn T).real S :=
    tendsto_nhds_unique (hμ S hS) ((hl i).2 S hS)
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ S)
    (measure_ne_top (maxwellMeasure hn T) S)).mp hz

#check @MaxwellNetwork.Roots.maxwell_pinned_end_to_end
#print axioms MaxwellNetwork.Roots.maxwell_pinned_end_to_end

#check @MaxwellNetwork.Roots.maxwell_horizontal_end_to_end
#print axioms MaxwellNetwork.Roots.maxwell_horizontal_end_to_end

#check @MaxwellNetwork.Roots.maxwell_two_sided
#print axioms MaxwellNetwork.Roots.maxwell_two_sided

#check @MaxwellNetwork.Roots.maxwell_isolated
#print axioms MaxwellNetwork.Roots.maxwell_isolated

#check @MaxwellNetwork.Roots.maxwell_closable
#print axioms MaxwellNetwork.Roots.maxwell_closable

#check @MaxwellNetwork.Roots.maxwell_continuous_spectrum
#print axioms MaxwellNetwork.Roots.maxwell_continuous_spectrum

#check @MaxwellNetwork.Roots.arc_exterior
#print axioms MaxwellNetwork.Roots.arc_exterior

#check @MaxwellNetwork.Roots.arc_weak
#print axioms MaxwellNetwork.Roots.arc_weak

#check @MaxwellNetwork.Roots.maxwell_pinning
#print axioms MaxwellNetwork.Roots.maxwell_pinning

#check @MaxwellNetwork.Roots.arc_euler
#print axioms MaxwellNetwork.Roots.arc_euler

#check @MaxwellNetwork.Roots.Angular.angular_reduction
#print axioms MaxwellNetwork.Roots.Angular.angular_reduction
#check @MaxwellNetwork.Roots.maxwell_directional_correlations
#print axioms MaxwellNetwork.Roots.maxwell_directional_correlations
