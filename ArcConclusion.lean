import ArcSpectrum

/-! Two-sided Arrhenius bounds directly on the best classical rate. The witnesses for strict optimality are smooth compactly supported tests. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


theorem maxwell_two_sided (hn : 3 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in 𝓝[>] 0,
      exp ((-(1/4)-ε)/T) < physicalGap hn T ∧
      physicalGap hn T < exp ((-(1/4)+ε)/T) ∧
      (∀ f, testClass f → physicalGap hn T*physicalVariance hn T f ≤ physicalEnergy hn T f) ∧
      (∀ r, physicalGap hn T < r → ∃ f, testClass f ∧
        physicalEnergy hn T f < r*physicalVariance hn T f) := by
  obtain ⟨hp,hL,_⟩ := maxwell_continuous_spectrum hn
  filter_upwards [self_mem_nhdsWithin,hp,
    hL.eventually (lt_mem_nhds (sub_lt_self _ hε)),
    hL.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))] with T ht hpos hlo hhi
  have ht' : 0 < T := ht
  refine ⟨?_,?_,(physical_poincare hn ht').2⟩
  · rw [← Real.lt_log_iff_exp_lt hpos.1,div_lt_iff₀ ht',mul_comm]
    exact hlo
  rw [← Real.log_lt_iff_lt_exp hpos.1,lt_div_iff₀ ht',mul_comm]
  exact hhi

theorem maxwell_isolated (hn : 3 ≤ n) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ T : ℝ in 𝓝[>] 0,
      0 < physicalGap hn T ∧ physicalGap hn T < 1/(4*exp ((1/4-δ)/T)) ∧
      ∀ s x, WeakMode (inclusion hn T) s x → x ≠ 0 → 0 < s →
        s ≤ 1/(4*exp ((1/4-δ)/T)) → s = physicalGap hn T := by
  obtain ⟨r,hr,hs,hw⟩ := choose_box hn (by norm_num : (0:ℝ)<1/4)
  have hw' : n*r^2 < 1/32 := by linarith
  obtain ⟨δ,hd,hl⟩ := (exterior_dirichlet_iff_localizes hn hr hs).mp
    ⟨1/8,by norm_num,arc_dirichlet hn (by norm_num)⟩
  have h := physical_exponential_upper hn (show 1/4-δ < 1/4 by linarith)
  refine ⟨δ,hd,?_⟩
  filter_upwards [localized_multiplicity hn hr hs hw' hd hl,
    h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))] with T hT he
  refine ⟨hT.1,?_,hT.2.2.2⟩
  change exp ((1/4-δ)/T) * physicalGap hn T < 1/4 at he
  rw [lt_div_iff₀ (by positivity)]
  linarith

end Roots
end MaxwellNetwork
