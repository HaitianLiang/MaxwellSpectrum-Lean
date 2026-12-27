import ArcClosure

/-! At small positive times the closed graph really is the graph of the horizontal gradient. The relaxed form domain agrees with the closure of the original smooth core. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


theorem arc_vertical_eq_bot (hn : 3 ≤ n) {T : ℝ} (ht : 0 < T)
    (hu : T/2 ≤ 1) (hs : speed n (T/2) ≤ 1) : vertical hn T = ⊥ := by
  apply le_bot_iff.mp
  intro v hv
  change v = 0
  apply PiLp.ext
  intro j
  cases j with
  | none => exact hv.2
  | some u => exact arc_zero_derivative hn ht hu hs hv u

theorem maxwell_closable (hn : 3 ≤ n) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, vertical hn T = ⊥ ∧
      (formDomain hn T : Set (Jet hn T)) = closure (coreSet hn T) ∧
      Function.Injective (fun v : jetGraph hn T => valueMap hn T v.val) := by
  have hh : Tendsto (fun T : ℝ => T/2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun T : ℝ => T) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).div_const 2
  have hs := hh.const_mul (angularRate n)
  rw [mul_zero] at hs
  filter_upwards [self_mem_nhdsWithin,hh.eventually (ge_mem_nhds zero_lt_one),
    hs.eventually (ge_mem_nhds zero_lt_one)] with T ht hu hv
  have ht' : 0 < T := ht
  have h := arc_vertical_eq_bot hn ht' hu (by rw [speed_linear (half_pos ht')]; exact hv)
  refine ⟨h,?_,?_⟩
  · rw [formDomain,h,Submodule.bot_orthogonal_eq_top,inf_eq_left.mpr le_top,jet_closure]
  intro x y hxy
  have hx : x.val-y.val ∈ vertical hn T :=
    ⟨(jetGraph hn T).sub_mem x.property y.property,show valueMap hn T (x.val-y.val) = 0 by
      rw [map_sub];exact sub_eq_zero.mpr hxy⟩
  rw [h,Submodule.mem_bot] at hx
  exact Subtype.ext (sub_eq_zero.mp hx)

theorem maxwell_horizontal_end_to_end (hn : 3 ≤ n) :
    (∀ᶠ T : ℝ in 𝓝[>] 0,
      (formDomain hn T : Set (Jet hn T)) = closure (coreSet hn T) ∧
      Function.Injective (fun v : jetGraph hn T => valueMap hn T v.val) ∧
      0 < physicalGap hn T ∧
      (∀ f, testClass f → physicalGap hn T * physicalVariance hn T f ≤ physicalEnergy hn T f) ∧
      (∀ r, physicalGap hn T < r → ∃ f, testClass f ∧
        physicalEnergy hn T f < r * physicalVariance hn T f) ∧
      (∀ j : Fin n, 0 < j.val → lowValue (inclusion hn T) j.val = physicalGap hn T) ∧
      Module.finrank ℝ (weakSpace (inclusion hn T) (physicalGap hn T)) = n - 1) ∧
    Tendsto (fun T => T * log (physicalGap hn T)) (𝓝[>] 0) (𝓝 (-(1/4))) ∧
    ∀ j : ℝ → ℕ, (∀ᶠ T : ℝ in 𝓝[>] 0, 0 < j T ∧ j T < n) →
      Tendsto (fun T => T * log (lowValue (inclusion hn T) (j T))) (𝓝[>] 0) (𝓝 (-(1/4))) := by
  obtain ⟨h,hg,hj⟩ := maxwell_continuous_spectrum hn
  refine ⟨?_,hg,hj⟩
  filter_upwards [self_mem_nhdsWithin,maxwell_closable hn,h] with T ht hc hT
  have hp := (physical_poincare hn (show 0 < T from ht)).2
  exact ⟨hc.2.1,hc.2.2,hT.1,hp.1,hp.2,hT.2⟩

end Roots
end MaxwellNetwork
