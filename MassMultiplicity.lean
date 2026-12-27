import MassCanonical

/-! Positivity, the full low spectrum, and exact weak multiplicity now require only one explicit localization inequality on smooth tests. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


variable (hn : 3 ≤ n) {r δ : ℝ}

theorem small_minimum (hr : 0 < r) (hs : r ≤ 1/4) (hw : n*r^2 < 1/32) (hd : 0 < δ) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, ∀ (ht : 0 < T) (x : formDomain hn T),
      minimalRead hn ht r (mark (originIndex hn)) x →
      exp ((1/4-δ)/T) * (n * (energy (inclusion hn T) x / ((n:ℝ)-1))) ≤ 1/512 := by
  let i := originIndex hn
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ)-1 := by linarith
  have hn₀ : (0:ℝ) < n := by linarith
  have hl := (trace_one_upper hn hw (show 1/4-δ < 1/4 by linarith)).const_mul (n:ℝ)
  have hm := (well_limit hn hr hs i).mul_const ((n:ℝ)-1)
  have h := hl.div hm (by positivity)
  rw [mul_zero,zero_div] at h
  filter_upwards [h.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/512))] with T hT
  intro ht x hx
  haveI := maxwell_probability hn ht
  let m := (maxwellMeasure hn T).real (well r i)
  have hpos : 0 < m := ENNReal.toReal_pos (well_mass_pos hn ht hr i).ne' (measure_ne_top _ _)
  change (n:ℝ)*(exp ((1/4-δ)/T) * traceEnergy hn T r (axis i)) / (m*((n:ℝ)-1)) ≤ 1/512 at hT
  refine le_trans ?_ hT
  rw [le_div_iff₀ (by positivity)]
  have hq := mul_le_mul_of_nonneg_left (minimal_upper hn ht hr hw i hx)
    (show 0 ≤ (n:ℝ)*exp ((1/4-δ)/T) by positivity)
  convert hq using 1
  · unfold m
    field_simp
    ring
  · ring

theorem localized_multiplicity (hr : 0 < r) (hs : r ≤ 1/4) (hw : n*r^2 < 1/32) (hd : 0 < δ)
    (hl : ∀ᶠ T : ℝ in 𝓝[>] 0, Localizes hn T r δ) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, 0 < physicalGap hn T ∧
      (∀ j : Fin n, 0 < j.val → lowValue (inclusion hn T) j.val = physicalGap hn T) ∧
      Module.finrank ℝ (weakSpace (inclusion hn T) (physicalGap hn T)) = n - 1 ∧
      (∀ s x, WeakMode (inclusion hn T) s x → x ≠ 0 → 0 < s →
        s ≤ 1/(4*exp ((1/4-δ)/T)) → s = physicalGap hn T) := by
  have hu := halfpower_decay 0 (neg_lt_zero.mpr hd)
  simp only [pow_zero,div_one] at hu
  filter_upwards [self_mem_nhdsWithin,hl,(localized_log hn hr hs hd hl).1,
    small_minimum hn hr hs hw hd,hu.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/512))]
    with T ht hL hg hsmall hu'
  have ht' : 0 < T := ht
  have hd' : exp (-δ/T) ≤ 1/512 := hu'
  obtain ⟨v,ho,hv⟩ := canonical_orbit hn ht' hr hw hL (by linarith)
  let c := energy (inclusion hn T) (v (originIndex hn)) / ((n:ℝ)-1)
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hc : 0 < c := div_pos (mark_energy_pos hn ht' hg (hv _).1) (by linarith)
  have hb : exp ((1/4-δ)/T) * (n*c) ≤ 1/512 := hsmall ht' _ (hv _)
  let C := canonicalComparison hn ht' hr hs hL hd' hc hb ho hv rfl
  rw [gap_value hn ht']
  exact physical_multiplicity ht' C (concrete_stability hn ht') r
    (fun x i => coordinates_apply hn ht' r (inclusion hn T x) i)
    (energy_positive hn T) hc le_rfl (hb.trans (by norm_num))

theorem localized_spectrum_log (hr : 0 < r) (hs : r ≤ 1/4) (hw : n*r^2 < 1/32) (hd : 0 < δ)
    (hl : ∀ᶠ T : ℝ in 𝓝[>] 0, Localizes hn T r δ)
    {j : ℝ → ℕ} (hj : ∀ᶠ T : ℝ in 𝓝[>] 0, 0 < j T ∧ j T < n) :
    Tendsto (fun T => T * log (lowValue (inclusion hn T) (j T))) (𝓝[>] 0) (𝓝 (-(1/4))) := by
  refine (localized_log hn hr hs hd hl).2.congr' ?_
  filter_upwards [localized_multiplicity hn hr hs hw hd hl,hj] with T h hT
  rw [← h.2.1 ⟨j T,hT.2⟩ hT.1]

end Roots
end MaxwellNetwork
