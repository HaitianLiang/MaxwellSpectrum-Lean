import PulseWeakBounds

/-! The exact physical gap is the lower envelope of positive-error rates. The uniform logarithmic law reaches the stated doubly exponential range. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


theorem weak_zero_gap (hn : 3 ≤ n) (T : ℝ) : weakGap hn T 0 = physicalGap hn T := by
  have h : weakRates hn T 0 = physicalRates hn T := by
    ext s
    constructor
    · intro hs f hf
      obtain ⟨B,hB⟩ := pulse_has_osc hn hf
      simpa using hs f hf B hB
    intro hs f hf B _
    simpa using hs f hf
  rw [weakGap,h,physicalGap]

theorem weak_exhaustion (hn : 3 ≤ n) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, IsGLB (weakGap hn T '' Set.Ioc 0 (pulseMax n)) (physicalGap hn T) := by
  filter_upwards [self_mem_nhdsWithin,weak_optimal hn] with T ht h
  have ht' : 0 < T := ht
  constructor
  · rintro _ ⟨a,ha,rfl⟩
    exact (h a ha.1.le ha.2).2
  intro s hs
  rw [gap_value hn ht']
  apply (physical_optimal hn ht').2
  intro f hf
  by_cases hv : 0 < physicalVariance hn T f
  · obtain ⟨B,hB⟩ := pulse_has_osc hn hf
    have hlim : Tendsto (fun a : ℝ => s * (physicalVariance hn T f - a*B^2))
        (𝓝[>] 0) (𝓝 (s*physicalVariance hn T f)) := by
      simpa using ((tendsto_const_nhds (x := physicalVariance hn T f)).sub
        ((show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds) |>.mul_const (B^2))).const_mul s
    apply le_of_tendsto hlim
    have hpos : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < physicalVariance hn T f - a*B^2 := by
      have hp : Tendsto (fun a : ℝ => a * B^2) (𝓝[>] 0) (𝓝 0) := by
        simpa using ((show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds)).mul_const (B^2)
      exact (hp.eventually (gt_mem_nhds hv)).mono (fun _ ha => sub_pos.mpr ha)
    filter_upwards [self_mem_nhdsWithin,hpos,eventually_nhdsWithin_of_eventually_nhds
      (ge_mem_nhds (pulseMax_pos hn))] with a ha hp hu
    have he : a ∈ Set.Ioc 0 (pulseMax n) := ⟨ha,hu⟩
    exact (mul_le_mul_of_nonneg_right (hs (Set.mem_image_of_mem _ he)) hp.le).trans
      ((h a he.1.le hu).1.1 f hf B hB)
  have hn' : 0 ≤ physicalVariance hn T f := integral_nonneg fun _ => sq_nonneg _
  rw [le_antisymm (not_lt.mp hv) hn',mul_zero]
  exact sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

theorem weak_log (hn : 3 ≤ n) {R : ℝ → ℝ}
    (hR : ∀ᶠ T : ℝ in 𝓝[>] 0, pulseError T ≤ R T ∧ R T ≤ pulseMax n) :
    Tendsto (fun T => T * log (weakGap hn T (R T))) (𝓝[>] 0) (𝓝 (-(1/4))) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    obtain ⟨v,hv,hv'⟩ := exists_between (show 1/4 < -a by linarith)
    filter_upwards [self_mem_nhdsWithin,hR,weak_uniform hn (by norm_num : (0:ℝ)<1/4) hv] with T ht hr h
    have hh := Real.log_le_log (exp_pos _) (h _ hr.1 hr.2).2.1
    rw [Real.log_exp,div_le_iff₀ (show 0 < T from ht)] at hh
    change a < T * log (weakGap hn T (R T))
    linarith
  intro b hb
  obtain ⟨u,hu,hu'⟩ := exists_between (show -b < 1/4 by linarith)
  filter_upwards [self_mem_nhdsWithin,hR,weak_uniform hn hu' (by norm_num : (1:ℝ)/4<1)] with T ht hr h
  obtain ⟨_,hl,hh⟩ := h _ hr.1 hr.2
  have he := Real.log_le_log ((exp_pos _).trans_le hl) hh
  rw [Real.log_exp,le_div_iff₀ (show 0 < T from ht)] at he
  change T * log (weakGap hn T (R T)) < b
  linarith

theorem weak_end_to_end (hn : 3 ≤ n) :
    (∀ᶠ T : ℝ in 𝓝[>] 0,
      IsGLB (weakGap hn T '' Set.Ioc 0 (pulseMax n)) (physicalGap hn T) ∧
      0 < weakGap hn T (pulseError T) ∧
      IsGreatest (weakRates hn T (pulseError T)) (weakGap hn T (pulseError T))) ∧
    Tendsto (fun T => T * log (weakGap hn T (exp (-exp ((1/512)/T)))))
      (𝓝[>] 0) (𝓝 (-(1/4))) := by
  have h := pulseError_zero.eventually (ge_mem_nhds (pulseMax_pos hn))
  refine ⟨?_,weak_log hn (R := pulseError) (h.mono fun _ ha => ⟨le_rfl,ha⟩)⟩
  filter_upwards [h,weak_exhaustion hn,weak_uniform hn (by norm_num : (0:ℝ)<1/4)
    (by norm_num : (1:ℝ)/4<1)] with T ht he hh
  have ha := hh _ le_rfl ht
  exact ⟨he,(exp_pos _).trans_le ha.2.1,ha.1⟩

end Roots
end MaxwellNetwork
