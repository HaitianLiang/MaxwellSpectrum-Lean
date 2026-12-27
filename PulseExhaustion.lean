import PulseUniform

/-! Exact exhaustion of the original physical gap. The short-time asymptotic permits a moving radius up to the stated exponential scale. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


theorem box_exhaustion (hn : 3 ≤ n) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, IsGLB (boxGap hn T '' Set.Ici 2) (physicalGap hn T) := by
  filter_upwards [self_mem_nhdsWithin,box_optimal hn] with T ht h
  have ht' : 0 < T := ht
  constructor
  · rintro _ ⟨R,hR,rfl⟩
    exact (h R hR).2
  intro s hs
  rw [gap_value hn ht']
  apply (physical_optimal hn ht').2
  intro f hf
  obtain ⟨R,_,hR⟩ := hf.2
  let L := max 2 R
  have hl : 2 ≤ L := le_max_left _ _
  have he := (h L hl).1.1 f hf fun z hz => hR z ((le_max_right _ _).trans hz)
  exact (mul_le_mul_of_nonneg_right (hs (Set.mem_image_of_mem _ (show L ∈ Set.Ici 2 from hl)))
    (show 0 ≤ physicalVariance hn T f from integral_nonneg fun _ => sq_nonneg _)).trans he

theorem box_log (hn : 3 ≤ n) {R : ℝ → ℝ}
    (hR : ∀ᶠ T : ℝ in 𝓝[>] 0, 2 ≤ R T ∧ R T ≤ pulseRadius T/2) :
    Tendsto (fun T => T * log (boxGap hn T (R T))) (𝓝[>] 0) (𝓝 (-(1/4))) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    obtain ⟨v,hv,hv'⟩ := exists_between (show 1/4 < -a by linarith)
    filter_upwards [self_mem_nhdsWithin,hR,box_uniform hn (by norm_num : (0:ℝ)<1/4) hv] with T ht hr h
    have hh := Real.log_le_log (exp_pos _) (h _ hr.1 hr.2).2.1
    rw [Real.log_exp,div_le_iff₀ (show 0 < T from ht)] at hh
    change a < T * log (boxGap hn T (R T))
    linarith
  intro b hb
  obtain ⟨u,hu,hu'⟩ := exists_between (show -b < 1/4 by linarith)
  filter_upwards [self_mem_nhdsWithin,hR,box_uniform hn hu' (by norm_num : (1:ℝ)/4<1)] with T ht hr h
  obtain ⟨_,hl,hh⟩ := h _ hr.1 hr.2
  have he := Real.log_le_log ((exp_pos _).trans_le hl) hh
  rw [Real.log_exp,le_div_iff₀ (show 0 < T from ht)] at he
  change T * log (boxGap hn T (R T)) < b
  linarith

theorem box_end_to_end (hn : 3 ≤ n) :
    (∀ᶠ T : ℝ in 𝓝[>] 0, IsGLB (boxGap hn T '' Set.Ici 2) (physicalGap hn T)) ∧
    (∀ᶠ T : ℝ in 𝓝[>] 0, ∀ R : ℝ, 2 ≤ R → R ≤ exp ((1/1024)/T)/2 →
      0 < boxGap hn T R ∧
      IsGreatest {s : ℝ | ∀ f, testClass f → (∀ z, R ≤ ‖z.2‖ → f z = 0) →
        s * physicalVariance hn T f ≤ physicalEnergy hn T f} (boxGap hn T R)) ∧
    ∀ R : ℝ → ℝ, (∀ᶠ T : ℝ in 𝓝[>] 0, 2 ≤ R T ∧ R T ≤ exp ((1/1024)/T)/2) →
      Tendsto (fun T => T * log (boxGap hn T (R T))) (𝓝[>] 0) (𝓝 (-(1/4))) := by
  refine ⟨box_exhaustion hn,?_,fun _ h => box_log hn h⟩
  filter_upwards [box_uniform hn (by norm_num : (0:ℝ)<1/4) (by norm_num : (1:ℝ)/4<1)] with T h
  intro R hR hs
  obtain ⟨ho,hl,_⟩ := h R hR hs
  exact ⟨(exp_pos _).trans_le hl,ho⟩

theorem pulse_optimal (hn : 3 ≤ n) :
    (∀ᶠ T : ℝ in 𝓝[>] 0, 0 < pulseGap hn T ∧ IsGreatest (pulseRates hn T) (pulseGap hn T)) ∧
    Tendsto (fun T => T * log (pulseGap hn T)) (𝓝[>] 0) (𝓝 (-(1/4))) := by
  refine ⟨?_,box_log hn (R := fun T => pulseRadius T/2)
    ((pulse_radius_grows 2).mono fun _ h => ⟨h,le_rfl⟩)⟩
  filter_upwards [(box_end_to_end hn).2.1,pulse_radius_grows 2] with T h ht
  exact h _ ht le_rfl

end Roots
end MaxwellNetwork
