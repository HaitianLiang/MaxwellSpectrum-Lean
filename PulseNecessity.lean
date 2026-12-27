import PulseSqueeze

/-! A test vanishing in the unit ball has second moment controlled by its variance. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


theorem pulse_exterior_variance (hn : 3 ≤ n) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, ∀ f, testClass f → pulseExteriorTest f →
      secondMoment hn T f ≤ 6 * physicalVariance hn T f := by
  have hu := spatial_tail_decay hn zero_le_one (by norm_num : (0:ℝ)< (3/2)*1^2)
  simp only [zero_div,exp_zero,one_mul] at hu
  filter_upwards [self_mem_nhdsWithin,hu.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/2))]
    with T ht hT
  have ht' : 0 < T := ht
  haveI := maxwell_probability hn ht'
  intro f hf hz
  let μ := maxwellMeasure hn T
  let S := (exterior n 1)ᶜ
  let a := ∫ z, f z.val ∂μ
  let g := fun z : State n => (f z.val-a)^2
  have hS : MeasurableSet S := (exterior_meas n 1).compl
  have hm : 1/2 ≤ μ.real S := by
    have h : (1:ℝ) ≤ μ.real (exterior n 1) + μ.real S := by
      have := measureReal_union_le (μ := μ) (exterior n 1) S
      simpa [S] using this
    have hx : μ.real (exterior n 1) ≤ 1/2 := hT
    linarith
  have hF : MemLp (fun z : State n => f z.val) 2 μ := entry_mem hn ht' hf none
  have hg : Integrable g μ := (hF.sub (memLp_const a)).integrable_sq
  have ha : 1/2 * a^2 ≤ ∫ z, g z ∂μ := by
    refine (mul_le_mul_of_nonneg_right hm (sq_nonneg _)).trans (le_trans (le_of_eq ?_)
      (integral_mono ((integrable_const (a^2)).indicator hS) hg ?_))
    · rw [integral_indicator hS,setIntegral_const,smul_eq_mul]
    intro z
    change S.indicator (fun _ => a^2) z ≤ (f z.val-a)^2
    by_cases hx : z ∈ S
    · rw [Set.indicator_of_mem hx,hz z.val (not_le.mp hx),zero_sub,neg_sq]
    rw [Set.indicator_of_not_mem hx]
    exact sq_nonneg _
  have hb : secondMoment hn T f ≤ 2 * (∫ z, g z ∂μ) + 2*a^2 := by
    have hh := integral_mono hF.integrable_sq ((hg.const_mul 2).add (integrable_const (2*a^2)))
      (show ∀ z : State n, (f z.val)^2 ≤ 2*g z + 2*a^2 from fun z => by
        unfold g; nlinarith [sq_nonneg (f z.val-2*a)])
    simp only [Pi.add_apply] at hh
    rw [integral_add (hg.const_mul _) (integrable_const _),integral_const_mul,
      integral_const,show μ.real Set.univ = 1 by simp,one_smul] at hh
    exact hh
  change secondMoment hn T f ≤ 6 * (∫ z, g z ∂μ)
  linarith

theorem pulse_dirichlet_upper (hn : 3 ≤ n) {u v : ℝ} (hv : u < v) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, exp (-u/T) ≤ physicalGap hn T → ExteriorDirichlet hn T v := by
  filter_upwards [self_mem_nhdsWithin,pulse_exterior_variance hn,exp_dominate 6 hv] with T ht h hv'
  intro hu f hf hz
  have hh := (mul_le_mul_of_nonneg_right hu
    (show 0 ≤ physicalVariance hn T f from integral_nonneg fun _ => sq_nonneg _)).trans
    ((physical_poincare hn (show 0 < T from ht)).2.1 f hf)
  rw [neg_div,exp_neg,inv_mul_le_iff₀ (exp_pos _)] at hh
  refine (h f hf hz).trans ((mul_le_mul_of_nonneg_left hh (by norm_num)).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hv' (sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)

end Roots
end MaxwellNetwork
