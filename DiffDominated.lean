import DiffCut
import Sectors

/-! Bounded convergence in the actual L² space, applied later separately in every derivative component. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


theorem bounded_two {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (u : ℕ → Lp ℝ 2 μ) (v : Lp ℝ 2 μ) (f : ℕ → X → ℝ) (g : X → ℝ)
    (hu : ∀ k, ⇑(u k) =ᵐ[μ] f k) (hv : ⇑v =ᵐ[μ] g)
    (hm : ∀ k, Measurable (f k)) (hg : Measurable g) (C : ℝ)
    (hf : ∀ k x, ‖f k x‖ ≤ C) (hb : ∀ x, ‖g x‖ ≤ C)
    (hl : ∀ x, Tendsto (fun k => f k x) atTop (𝓝 (g x))) :
    Tendsto u atTop (𝓝 v) := by
  have hi : Tendsto (fun k => ∫ x, (f k x-g x)^2 ∂μ) atTop
      (𝓝 (∫ _ : X, (0:ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (C+C)^2)
      (fun k => ((hm k |>.sub hg).pow_const 2).aestronglyMeasurable)
      (integrable_const _) (fun k => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
        (add_le_add (hf k x) (hb x))) _
    · simpa using ((hl x).sub_const (g x)).pow 2
  rw [integral_zero] at hi
  have he (k : ℕ) : ‖u k - v‖^2 = ∫ x, (f k x-g x)^2 ∂μ := by
    rw [Pair.l2_square]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (u k) v,hu k,hv] with x hx h₁ h₂
    rw [hx,Pi.sub_apply,h₁,h₂]
  simp_rw [← he] at hi
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hi.sqrt

open scoped ContDiff

theorem cutoff_meas (hn : 3 ≤ n) (a : ℝ) (j : Slot n) :
    Measurable (fun x => component hn (cutoff a) x j) := by
  have hd : ContDiff ℝ ∞ (spatialBump n) := (spatialBump n).contDiff
  have hm : Measurable (fun x : State n => a • x.val.2) :=
    measurable_const.smul (measurable_snd.comp measurable_subtype_coe)
  cases j with
  | none => exact hd.continuous.measurable.comp hm
  | some u =>
    simp only [cutoff_diff]
    have hc : Continuous (fun z : Space n × Space n => fderiv ℝ (spatialBump n) z.1 (a • z.2)) :=
      ((hd.continuous_fderiv (by simp)).comp continuous_fst).clm_apply
        (continuous_const.smul continuous_snd)
    exact hc.measurable.comp (hm.prodMk (velocity_meas hn u))

theorem cutoff_cont (hn : 3 ≤ n) (x : State n) (j : Slot n) :
    Continuous (fun a => component hn (cutoff a) x j) := by
  have hd : ContDiff ℝ ∞ (spatialBump n) := (spatialBump n).contDiff
  cases j with
  | none => exact hd.continuous.comp (continuous_id.smul continuous_const)
  | some u =>
    simp only [cutoff_diff]
    exact ((hd.continuous_fderiv (by simp)).comp (continuous_id.smul continuous_const)).clm_apply
      (continuous_id.smul continuous_const)

end Roots
end MaxwellNetwork
