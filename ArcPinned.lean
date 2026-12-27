import ArcClosed

/-! One statement for the endpoint law, the best smooth Poincaré constant, the
inequality on the entire graph closure, the low modes and the sharp exponent. -/
noncomputable section

open Filter Real Set MeasureTheory Finset
open scoped Topology ContDiff
open MaxwellNetwork MaxwellNetwork.Roots BridgeSpectrum

namespace MaxwellNetwork.Roots

theorem maxwell_pinned_end_to_end {n : ℕ} (hn : 3 ≤ n) :
    (∀ T : ℝ, 0 < T →
      IsProbabilityMeasure (maxwellMeasure hn T) ∧
      ∀ i : Fin n,
      (∀ r : ℝ, 0 < r →
        0 < (terminal (prior hn T) hn (T/2)).real (tube (ray i, 0) r)) ∧
      ∀ S : Set (State n), MeasurableSet S →
        Tendsto (fun r =>
          (experiment (prior hn T) hn (T/2)).real (S ×ˢ tube (ray i, 0) r) /
          (terminal (prior hn T) hn (T/2)).real (tube (ray i, 0) r))
          (𝓝[>] 0) (𝓝 ((maxwellMeasure hn T).real S))) ∧
    (∀ᶠ T : ℝ in 𝓝[>] 0,
      0 < physicalGap hn T ∧
      IsGreatest {s : ℝ | ∀ f : Full n → ℝ,
        (ContDiff ℝ ∞ (f ∘ quotientPoint) ∧ ∃ R : ℝ, 0 < R ∧
          ∀ x : Full n, R ≤ ‖x.2‖ → f x = 0) →
        s * (∫ x, (f x.val - ∫ y, f y.val ∂maxwellMeasure hn T)^2 ∂maxwellMeasure hn T) ≤
          ∑ u : Dir n, ∫ x, (deriv (fun a => f (curve hn x u a)) 0)^2 ∂maxwellMeasure hn T}
        (physicalGap hn T) ∧
      (formDomain hn T : Set (Jet hn T)) = closure (coreSet hn T) ∧
      Function.Injective (fun v : jetGraph hn T => valueMap hn T v.val) ∧
      (∀ w ∈ closure (coreSet hn T),
        physicalGap hn T *
          (∫ x, (w none x - ∫ y, w none y ∂maxwellMeasure hn T)^2 ∂maxwellMeasure hn T) ≤
          ∑ u : Dir n, ∫ x, (w (some u) x)^2 ∂maxwellMeasure hn T) ∧
      (∀ j : Fin n, 0 < j.val → lowValue (inclusion hn T) j.val = physicalGap hn T) ∧
      Module.finrank ℝ (weakSpace (inclusion hn T) (physicalGap hn T)) = n - 1) ∧
    Tendsto (fun T => T * log (physicalGap hn T)) (𝓝[>] 0) (𝓝 (-(1/4))) ∧
    (∀ j : ℝ → ℕ, (∀ᶠ T : ℝ in 𝓝[>] 0, 0 < j T ∧ j T < n) →
      Tendsto (fun T => T * log (lowValue (inclusion hn T) (j T)))
        (𝓝[>] 0) (𝓝 (-(1/4)))) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in 𝓝[>] 0,
      exp ((-(1/4)-ε)/T) < physicalGap hn T ∧
      physicalGap hn T < exp ((-(1/4)+ε)/T)) ∧
    (∃ δ : ℝ, 0 < δ ∧ ∀ᶠ T : ℝ in 𝓝[>] 0,
      0 < physicalGap hn T ∧ physicalGap hn T < 1/(4*exp ((1/4-δ)/T)) ∧
      ∀ s x, WeakMode (inclusion hn T) s x → x ≠ 0 → 0 < s →
        s ≤ 1/(4*exp ((1/4-δ)/T)) → s = physicalGap hn T) := by
  obtain ⟨he,hl,hj⟩ := maxwell_horizontal_end_to_end hn
  refine ⟨?_,?_,hl,hj,?_,maxwell_isolated hn⟩
  · intro T ht
    refine ⟨maxwell_probability hn ht, fun i => ⟨?_,?_⟩⟩
    · exact fun r hr => tube_pos (prior hn T) hn (half_pos ht) (ray i,0) (ray_sum i) hr
    · intro S hS
      simpa only [add_zero, maxwell_same] using
        maxwell_pinning hn ht i 0 (by simp) hS
  · filter_upwards [self_mem_nhdsWithin,he] with T ht h
    have ht' : 0 < T := ht
    obtain ⟨hcl,hinj,hpos,hineq,hopt,hval,hdim⟩ := h
    refine ⟨hpos,⟨hineq,?_⟩,hcl,hinj,?_,hval,hdim⟩
    · intro s hs
      refine le_of_not_gt fun h => ?_
      obtain ⟨f,hf,hlt⟩ := hopt s h
      exact (not_lt_of_ge (hs f hf)) hlt
    · intro w hw
      rw [← hcl] at hw
      let z : formDomain hn T := ⟨w,hw⟩
      haveI := maxwell_probability hn ht'
      have hp := (domain_optimal hn ht').1 z
      rw [← gap_value hn ht',← cost_variance, cost_integral, Pair.integratedVariance,
        value_apply, show (maxwellMeasure hn T).real Set.univ = 1 by simp,
        div_one,energy_formula] at hp
      simp_rw [Pair.l2_square] at hp
      exact hp
  · intro ε hε
    filter_upwards [maxwell_two_sided hn hε] with T h
    exact ⟨h.1,h.2.1⟩

end MaxwellNetwork.Roots
