import PulsePoincare

/-! A fixed spatial cutoff of an angular plateau gives a single compact trial, flat away from the seam and the spatial exterior. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


open Metric

theorem pulse_cut_one {z : Full n} (hz : ‖z.2‖ < 1) : cutoff 1 z = 1 := by
  rw [cutoff,one_smul]
  apply (spatialBump n).one_of_mem_closedBall
  rw [mem_closedBall,dist_zero_right]
  exact hz.le

theorem pulse_cut_zero {z : Full n} (hz : 2 ≤ ‖z.2‖) : cutoff 1 z = 0 := by
  rw [cutoff,one_smul]
  apply (spatialBump n).zero_of_le_dist
  rw [dist_zero_right]
  exact hz

theorem pulse_cut_const (hn : 3 ≤ n) {x : State n} (hx : ‖x.val.2‖ < 1) (u : Dir n) :
    component hn (cutoff 1) x (some u) = 0 := by
  have hh : ⇑(spatialBump n) =ᶠ[𝓝 x.val.2] fun _ => (1:ℝ) :=
    (spatialBump n).eventuallyEq_one_of_mem_ball (by rw [mem_ball,dist_zero_right]; exact hx)
  rw [cutoff_diff,one_smul,hh.fderiv_eq]
  simp

def pulseSeam (n : ℕ) (ρ : ℝ) := angularEvent (seam n ρ) ∪ exterior n 1

theorem pulse_cut_energy (hn : 3 ≤ n) {ρ : ℝ} (hm : 0 < margin ρ) (i : Fin n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 0 < T →
      physicalEnergy hn T (truncated ρ i 1) ≤ (maxwellMeasure hn T).real (pulseSeam n ρ) * C := by
  choose B hB using (fun u => truncated_bound hn ρ i (some u))
  refine ⟨∑ u, (B u)^2,sum_nonneg fun _ _ => sq_nonneg _,?_⟩
  intro T ht
  haveI := maxwell_probability hn ht
  let μ := maxwellMeasure hn T
  let S := pulseSeam n ρ
  have hS : MeasurableSet S := (event_meas (seam_meas n ρ)).union (exterior_meas n 1)
  rw [physicalEnergy,mul_sum]
  refine sum_le_sum fun u _ => ?_
  let F (x : State n) := component hn (truncated ρ i 1) x (some u)
  have hF : Integrable (fun x => (F x)^2) μ :=
    (entry_mem hn ht (truncated_smooth ρ i zero_lt_one) (some u)).integrable_sq
  refine le_trans (integral_mono hF ((integrable_const ((B u)^2)).indicator hS) ?_) (le_of_eq ?_)
  · intro x
    change (F x)^2 ≤ S.indicator (fun _ => (B u)^2) x
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx,← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hB u 1 (by norm_num) x) _
    have h₁ : x ∉ angularEvent (seam n ρ) := fun ha => hx (Or.inl ha)
    have h₂ : ‖x.val.2‖ < 1 := not_le.mp fun ha => hx (Or.inr ha)
    simp only [Set.indicator_of_not_mem hx,F,truncated_entry,plateau_flat hn hm i u x h₁,
      pulse_cut_const hn h₂,zero_mul,mul_zero,zero_add,zero_pow (by decide : 2 ≠ 0),le_refl]
  rw [integral_indicator hS,setIntegral_const,smul_eq_mul]

theorem pulse_seam_decay (hn : 3 ≤ n) {ρ u : ℝ} (hp : 0 < ρ) (hr : ρ < 1/2) (hu : u < ρ^2) :
    Tendsto (fun T => exp (u/T) * (maxwellMeasure hn T).real (pulseSeam n ρ))
      (𝓝[>] 0) (𝓝 0) := by
  have h := (seam_rate hn hp hr hu).add (spatial_tail_decay hn zero_le_one
    (show u < (3/2)*1^2 by nlinarith))
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => mul_nonneg (exp_pos _).le measureReal_nonneg) ?_
  filter_upwards [self_mem_nhdsWithin] with T ht
  haveI := maxwell_probability hn (show 0 < T from ht)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (measureReal_union_le _ _) (exp_pos _).le

end Roots
end MaxwellNetwork
