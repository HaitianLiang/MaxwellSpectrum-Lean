import PulseNecessity

/-! The global logarithmic law and the exterior problem have exactly the same exponential threshold at 1/4. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


theorem pulse_log_iff_dirichlet (hn : 3 ≤ n) :
    ((∀ᶠ T : ℝ in 𝓝[>] 0, 0 < physicalGap hn T) ∧
      Tendsto (fun T => T * log (physicalGap hn T)) (𝓝[>] 0) (𝓝 (-(1/4)))) ↔
    (∀ v : ℝ, 1/4 < v → ∀ᶠ T : ℝ in 𝓝[>] 0, ExteriorDirichlet hn T v) := by
  constructor
  · rintro ⟨hp,hl⟩ v hv
    obtain ⟨u,hu,hv'⟩ := exists_between hv
    filter_upwards [self_mem_nhdsWithin,hp,pulse_dirichlet_upper hn hv',
      hl.eventually (le_mem_nhds (neg_lt_neg hu))] with T ht hT h h'
    have hx : -u ≤ T * log (physicalGap hn T) := h'
    apply h
    rw [← Real.le_log_iff_exp_le hT,div_le_iff₀ (show 0 < T from ht)]
    linarith
  intro h
  have hl (u : ℝ) (hu : 1/4 < u) :
      ∀ᶠ T : ℝ in 𝓝[>] 0, exp (-u/T) ≤ physicalGap hn T := by
    obtain ⟨v,hv,hv'⟩ := exists_between (lt_min hu (by norm_num : (1:ℝ)/4 < 1/2))
    filter_upwards [h v hv,pulse_dirichlet_lower hn hu (hv'.trans_le (min_le_left _ _))
      (hv'.trans_le (min_le_right _ _))] with T hT h'
    exact h' hT
  refine ⟨?_,barrier_log_law hl (fun _ hu => physical_exponential_upper hn hu)⟩
  filter_upwards [hl 1 (by norm_num)] with T ht
  exact (exp_pos _).trans_le ht

end Roots
end MaxwellNetwork
