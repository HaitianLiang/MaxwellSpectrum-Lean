import DiffLocal

/-! A locally integrable dominating function from pinned inverse moments gives continuity at every spatial and angular displacement. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


open Pair.Rotating Regularity

theorem local_control_sum (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t) (y d : Coord n) :
    ∃ H : Drivers n → ℝ≥0∞, (∫⁻ w, H w ∂batch n) ≠ ⊤ ∧
    ∀ v : Coord n, (∀ i, |2*π*v i - 2*π*d i| ≤ 1) → ∀ᵐ w ∂batch n,
      ∑ i, controlWeight hn t y v w i ≤ H w := by
  let B := fun i => pinned (angularDriver hn i)
  let G := fun i => patchWeight (B i) (speed n t) (2*π*y i) (2*π*d i) n
  have h (i) := weight_spec (B i) (pinned_law _) (speed_pos hn ht) (2*π*y i) (2*π*d i) n
  have hm (i) : Measurable (fun w => ENNReal.ofReal (G i w)) :=
    (Regularity.weight_meas (B i) _ _ _ n).ennreal_ofReal
  refine ⟨fun w => ∑ i, ENNReal.ofReal (G i w),?_,?_⟩
  · rw [lintegral_finset_sum _ (fun i _ => hm i)]
    refine (ENNReal.sum_lt_top.mpr ?_).ne
    intro i _
    have hi : Integrable (G i) (batch n) := (h i).1
    have hnn : ∀ w, 0 ≤ G i w := weight_nn (B i) _ _ _ n
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hnn)]
    exact ENNReal.ofReal_lt_top
  intro v hv
  filter_upwards [ae_all_iff.mpr (fun i => (h i).2.2)] with w hw
  exact sum_le_sum fun i _ => ENNReal.ofReal_le_ofReal (hw i _ (hv i))

theorem profile_continuous (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t) (y : Coord n) :
    Continuous (fun z : Cover n => profile hn t y z.1 z.2) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨H,hH,hB⟩ := local_control_sum hn ht y x.1
  let D := fun w => peak (2*t)^n * H w
  have hd : (∫⁻ w, D w ∂batch n) ≠ ⊤ := by
    have hp : peak (2*t)^n ≠ ⊤ := (ENNReal.pow_lt_top ENNReal.ofReal_lt_top).ne
    unfold D
    rw [lintegral_const_mul' _ _ hp]
    exact ENNReal.mul_ne_top hp hH
  refine tendsto_lintegral_filter_of_dominated_convergence (μ := batch n)
    (F := fun z : Cover n => fun w => pinWeight hn t y z.1 w z.2)
    (f := fun w => pinWeight hn t y x.1 w x.2) D
    (Eventually.of_forall fun _ => weight_meas hn t y measurable_const measurable_id measurable_const)
    ?_ hd ?_
  · have h : ∀ᶠ z : Cover n in 𝓝 x, ∀ i, |2*π*z.1 i - 2*π*x.1 i| ≤ 1 := by
      apply eventually_all.mpr
      intro i
      have hc : Continuous (fun z : Cover n => |2*π*z.1 i - 2*π*x.1 i|) := by fun_prop
      exact (hc.continuousAt.eventually (gt_mem_nhds (by simp : |2*π*x.1 i - 2*π*x.1 i| < 1))).mono
        fun _ h => h.le
    filter_upwards [h] with z hz
    filter_upwards [hB z.1 hz,pinned_good hn ht y z.1] with w hw hg
    exact (weight_bound hn ht y z.1 w hg z.2).trans (mul_le_mul_left' hw _)
  filter_upwards [pinned_good hn ht y x.1] with w hw
  exact pinWeight_continuity hn ht y w x hw

end Roots
end MaxwellNetwork
