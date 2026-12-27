import PulseTrials

/-! Unconditional logarithmic asymptotics on trial subspaces subject to the explicit non-escape test. The original min–max value is compared separately. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity

theorem pulse_trial_bound (hn : 3 ≤ n) {ρ : ℝ} (hp : 0 < ρ) (hr : ρ < 1/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in 𝓝[>] 0, ∀ k : ℕ, k ≤ n →
      (maxwellMeasure hn T).real (angularEvent (seam n ρ)) * C ∈
        pulseBounds hn T k := by
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  let m := 1/(2*(n:ℝ))
  have hm : 0 < m := by unfold m; positivity
  obtain ⟨r,hr₀,hr₁,hr₂⟩ := choose_box hn hp
  choose C hC hv using (trial_family hn (margin_pos hp hr))
  refine ⟨(∑ i, C i)/m,div_nonneg (sum_nonneg fun i _ => hC i) hm.le,?_⟩
  have h : m < 1/(n:ℝ) := one_div_lt_one_div_of_lt hn' (by linarith)
  let j := originIndex hn
  filter_upwards [self_mem_nhdsWithin,(well_limit hn hr₀ hr₁ j).eventually (lt_mem_nhds h),pulse_trial_small hn hm]
    with T ht hm' htail
  have ht' : 0 < T := ht
  choose v hv' he using (fun i => hv i T ht')
  intro k hk
  rw [← mul_div_assoc]
  apply pulse_synthesis hn ht' v hm htail hv' _ _ hk
  · intro a
    exact (mul_le_mul_of_nonneg_right (le_of_lt hm') (sq_nonneg _)).trans
      (trial_control hn ht' hp hr hr₂ hr₀ hr₁ hv' a j)
  rw [mul_sum]
  exact sum_le_sum fun i _ => he i

theorem pulse_upper (hn : 3 ≤ n) {u : ℝ} (hu : u < 1/4) {j : ℝ → ℕ}
    (hj : ∀ᶠ T : ℝ in 𝓝[>] 0, j T < n) :
    Tendsto (fun T => exp (u/T) * pulseLevel hn T (j T)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨ρ,hp,hr,hs⟩ := choose_width hu
  obtain ⟨C,_,hC⟩ := pulse_trial_bound hn hp hr
  have h := (seam_rate hn hp hr hs).mul_const C
  rw [zero_mul] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [hC,hj] with T hc hk
    exact mul_nonneg (exp_pos _).le (le_csInf ⟨_,hc (j T + 1) hk⟩ fun _ h => h.1)
  filter_upwards [hC,hj] with T hc hk
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (csInf_le (show BddBelow (pulseBounds hn T (j T+1)) from ⟨0,fun _ h => h.1⟩) (hc (j T + 1) hk)) (exp_pos _).le


theorem pulse_levels (hn : 3 ≤ n) {u : ℝ} (hu : 1/4 < u) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, ∀ j : ℕ, 0 < j → j < n →
      (pulseBounds hn T (j+1)).Nonempty ∧
      lowValue (inclusion hn T) j ≤ pulseLevel hn T j ∧
      exp (-u/T) ≤ pulseLevel hn T j := by
  obtain ⟨C,_,h⟩ := pulse_trial_bound hn (by norm_num : (0:ℝ)<1/4) (by norm_num)
  filter_upwards [pulse_lower hn hu,h] with T hl ht
  intro j hj hk
  have hne : (pulseBounds hn T (j+1)).Nonempty := ⟨_,ht (j+1) hk⟩
  exact ⟨hne,le_csInf hne fun l h => level_le (pulse_sub hn _ _ h),
    le_csInf hne (hl (by omega))⟩

theorem pulse_spectrum (hn : 3 ≤ n) :
    (∀ᶠ T : ℝ in 𝓝[>] 0, ∀ j : ℕ, 0 < j → j < n →
      (pulseBounds hn T (j+1)).Nonempty ∧
      lowValue (inclusion hn T) j ≤ pulseLevel hn T j ∧ 0 < pulseLevel hn T j) ∧
    (∀ j : ℝ → ℕ, (∀ᶠ T : ℝ in 𝓝[>] 0, 0 < j T ∧ j T < n) →
      Tendsto (fun T => T * log (pulseLevel hn T (j T))) (𝓝[>] 0) (𝓝 (-(1/4)))) ∧
    (∃ δ : ℝ, 0 < δ ∧ ∀ᶠ T : ℝ in 𝓝[>] 0, ∀ {k : ℕ}, n < k →
      ∀ r ∈ pulseBounds hn T k, exp (-(1/4-δ)/T) ≤ r) := by
  refine ⟨?_,?_,pulse_above_cluster hn⟩
  · filter_upwards [pulse_levels hn (by norm_num : (1:ℝ)/4<1)] with T ht
    intro j hj hj'
    obtain ⟨ha,hb,hc⟩ := ht j hj hj'
    exact ⟨ha,hb,(exp_pos _).trans_le hc⟩
  intro j hj
  refine barrier_log_law ?_ (fun _ hu => pulse_upper hn hu (hj.mono fun _ h => h.2))
  intro u hu
  filter_upwards [pulse_levels hn hu,hj] with T ht hj'
  exact (ht _ hj'.1 hj'.2).2.2

end Roots
end MaxwellNetwork
