import PulseFlux

/-! Any violation of the predicted exponential lower bound would force nearly all of the actual variance outside the growing ball. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


theorem pulse_lost_le_variance (hn : 3 ≤ n) {T : ℝ} (ht : 0 < T)
    {f : Full n → ℝ} (hf : testClass f) (R : ℝ) :
    pulseLost hn T R f ≤ physicalVariance hn T f :=
  setIntegral_le_integral (pulseMass_int hn ht hf (pulseMean hn T f)) (ae_of_all _ fun _ => sq_nonneg _)

theorem pulse_escape_all (hn : 3 ≤ n) {v : ℝ} (hv : 1/4 < v) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ T : ℝ in 𝓝[>] 0, ∀ f, testClass f →
      physicalEnergy hn T f ≤ exp (-v/T) * physicalVariance hn T f →
      (1-exp (-δ/T))*physicalVariance hn T f ≤ pulseLost hn T (pulseRadius T) f := by
  obtain ⟨u,hu,hu'⟩ := exists_between hv
  let δ := min (v-u) 1/2
  have hd : 0 < δ := half_pos (lt_min (sub_pos.mpr hu') zero_lt_one)
  have ha : u + -v < -δ := by unfold δ; linarith [min_le_left (v-u) 1]
  have hb : -1 < -δ := by unfold δ; linarith [min_le_right (v-u) 1]
  refine ⟨δ,hd,?_⟩
  filter_upwards [self_mem_nhdsWithin,pulse_global hn hu,exp_dominate 2 ha,exp_dominate 2 hb]
    with T ht h h₁ h₂
  intro f hf hvf
  have hV : 0 ≤ physicalVariance hn T f := integral_nonneg fun _ => sq_nonneg _
  have he := h f hf 1 le_rfl
  rw [one_pow,one_mul,mul_one] at he
  rw [add_div,exp_add] at h₁
  have hL := pulse_lost_le_variance hn (show 0 < T from ht) hf (pulseRadius T)
  linarith only [he,mul_le_mul_of_nonneg_left hvf (exp_pos (u/T)).le,
    mul_le_mul_of_nonneg_right h₁ hV,mul_le_mul_of_nonneg_right h₂ hV,
    mul_le_mul_of_nonneg_left hL (exp_pos (-1/T)).le]

theorem pulse_escape_certificate (hn : 3 ≤ n) {v : ℝ} (hv : 1/4 < v) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ T : ℝ in 𝓝[>] 0, physicalGap hn T < exp (-v/T) →
      ∃ f, testClass f ∧ 0 < physicalVariance hn T f ∧
        physicalEnergy hn T f < exp (-v/T)*physicalVariance hn T f ∧
        pulseMass hn T (pulseRadius T) f (pulseMean hn T f) ≤
          exp (-δ/T)*physicalVariance hn T f := by
  obtain ⟨δ,hd,h⟩ := pulse_escape_all hn hv
  refine ⟨δ,hd,?_⟩
  filter_upwards [self_mem_nhdsWithin,h] with T ht hT
  have ht' : 0 < T := ht
  intro hp
  obtain ⟨f,hf,he⟩ := (physical_poincare hn ht').2.2 _ hp
  have hE : 0 ≤ physicalEnergy hn T f := sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  refine ⟨f,hf,pos_of_mul_pos_right (hE.trans_lt he) (exp_pos _).le,he,?_⟩
  have hh : pulseLost hn T (pulseRadius T) f +
      pulseMass hn T (pulseRadius T) f (pulseMean hn T f) = physicalVariance hn T f :=
    integral_add_compl (exterior_meas _ _) (pulseMass_int hn ht' hf (pulseMean hn T f))
  linarith only [hh,hT f hf he.le]

end Roots
end MaxwellNetwork
