import MassBound

/-! Exponential decay of arbitrary angular events below their action surplus. The terminal and midpoint laws are the actual laws constructed from the drivers. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


theorem halfpower_decay (n : ℕ) {a : ℝ} (ha : a < 0) :
    Tendsto (fun T => exp (a/T) / (T/2)^n) (𝓝[>] 0) (𝓝 0) := by
  refine decay ha ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with T hT
    have ht : 0 < T := hT
    positivity
  have h₀ : Tendsto (fun T : ℝ => T) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h₁ : Tendsto (fun T : ℝ => log T*T) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.rpow_one] using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one
  have h := (tendsto_const_nhds (x := a)).sub
    ((h₁.sub (h₀.const_mul (log 2))).const_mul (n:ℝ))
  simp only [mul_zero,sub_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T hT
  have ht : 0 < T := hT
  rw [Real.log_div (by positivity) (by positivity),Real.log_exp,Real.log_pow,
    Real.log_div ht.ne' (by norm_num)]
  field_simp
  ring

theorem min_nonnegative (i : Fin n) : 0 ≤ actionMin n := by
  unfold actionMin
  rw [← ray_length i]
  exact div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)

theorem angular_decay (hn : 3 ≤ n) {S : Set (Torus n)} (i : Fin n)
    (hS : MeasurableSet S) {H u : ℝ} (h : highCost (ray i) S H)
    (hu : u + actionMin n < H) (hp : 0 < H) :
    Tendsto (fun T => exp (u/T) * (maxwellMeasure hn T).real (angularEvent S))
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨a,ha₀,ha₁⟩ := exists_between (show max 0 (u+actionMin n) < H from max_lt hp hu)
  have ha := (le_max_right _ _).trans_lt ha₀
  have hap := (le_max_left _ _).trans_lt ha₀
  let η := (H-a)/H
  have he : 0 < η := div_pos (sub_pos.mpr ha₁) hp
  have he' : η ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  have hf : a = (1-η)*H := by unfold η; field_simp
  let C := (angularLoss n η).toReal / (baseline n).toReal
  have hl := (halfpower_decay n (show u+(actionMin n-a) < 0 by linarith)).const_mul C
  rw [mul_zero] at hl
  have h₀ : Tendsto (fun T : ℝ => T/2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun T : ℝ => T) (𝓝[>] 0) (𝓝 0) from
      tendsto_id.mono_left nhdsWithin_le_nhds).div_const 2
  have h₁ := h₀.const_mul (angularRate n)
  rw [mul_zero] at h₁
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (Eventually.of_forall fun T => mul_nonneg (exp_pos _).le measureReal_nonneg) ?_
  filter_upwards [self_mem_nhdsWithin,h₀.eventually (ge_mem_nhds he),
    h₁.eventually (ge_mem_nhds zero_lt_one)] with T ht ht' hs
  have hw : speed n (T/2) ≤ 1 := by rw [speed_linear (half_pos (show 0 < T from ht))]; exact hs
  refine (mul_le_mul_of_nonneg_left (mass_real_bound hn i ht hw he he' ht' hf hS h)
    (exp_pos (u/T)).le).trans (le_of_eq ?_)
  rw [add_div,Real.exp_add]
  unfold C
  ring

end Roots
end MaxwellNetwork
