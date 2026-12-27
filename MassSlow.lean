import MassCombination

/-! Exponential upper estimate simultaneously for all moving low variational levels of the continuous Maxwell model. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


theorem synthesis_bound (hn : 3 ≤ n) {T m E : ℝ} (v : Fin n → formDomain hn T) (hm : 0 < m)
    (hv : ∀ a, m * ‖a‖^2 ≤ ‖inclusion hn T (synthesis v a)‖^2)
    (he : ∑ i, energy (inclusion hn T) (v i) ≤ E)
    {k : ℕ} (hk : k ≤ n) :
    E / m ∈ bounds (inclusion hn T).toLinearMap (energy (inclusion hn T)) k := by
  have hp : 0 ≤ E := le_trans (sum_nonneg fun _ _ => energy_positive _ _ _) he
  have hi : Function.Injective (synthesis v) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    by_contra h
    have h' := hv a
    rw [ha,map_zero,norm_zero,zero_pow (by decide : 2 ≠ 0)] at h'
    exact (not_le.mpr (mul_pos hm (pow_pos (norm_pos_iff.mpr h) 2))) h'
  refine ⟨by positivity,(synthesis v).comp (pad n k),hi.comp (pad_injective hk),?_⟩
  intro x
  let a := pad n k x
  refine (combination_cost hn v a).trans ?_
  calc
    _ ≤ ‖a‖^2 * E := mul_le_mul_of_nonneg_left he (sq_nonneg _)
    _ = E/m * (m * ‖a‖^2) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hv a) (by positivity)

theorem slow_bound (hn : 3 ≤ n) {ρ : ℝ} (hp : 0 < ρ) (hr : ρ < 1/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in 𝓝[>] 0, ∀ k : ℕ, k ≤ n →
      (maxwellMeasure hn T).real (angularEvent (seam n ρ)) * C ∈
        bounds (inclusion hn T).toLinearMap (energy (inclusion hn T)) k := by
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  let m := 1/(2*(n:ℝ))
  have hm : 0 < m := by unfold m; positivity
  obtain ⟨r,hr₀,hr₁,hr₂⟩ := choose_box hn hp
  choose C hC hv using (trial_family hn (margin_pos hp hr))
  refine ⟨(∑ i, C i)/m,div_nonneg (sum_nonneg fun i _ => hC i) hm.le,?_⟩
  have h : m < 1/(n:ℝ) := one_div_lt_one_div_of_lt hn' (by linarith)
  let j := originIndex hn
  filter_upwards [self_mem_nhdsWithin,(well_limit hn hr₀ hr₁ j).eventually (lt_mem_nhds h)]
    with T ht hm'
  have ht' : 0 < T := ht
  choose v hv' he using (fun i => hv i T ht')
  intro k hk
  rw [← mul_div_assoc]
  apply synthesis_bound hn v hm _ _ hk
  · intro a
    exact (mul_le_mul_of_nonneg_right (le_of_lt hm') (sq_nonneg _)).trans
      (trial_control hn ht' hp hr hr₂ hr₀ hr₁ hv' a j)
  rw [mul_sum]
  exact sum_le_sum fun i _ => he i

theorem slow_exponential (hn : 3 ≤ n) {u : ℝ} (hu : u < 1/4) {j : ℝ → ℕ}
    (hj : ∀ᶠ T : ℝ in 𝓝[>] 0, j T < n) :
    Tendsto (fun T => exp (u/T) * lowValue (inclusion hn T) (j T)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨ρ,hp,hr,hs⟩ := choose_width hu
  obtain ⟨C,_,hC⟩ := slow_bound hn hp hr
  have h := (seam_rate hn hp hr hs).mul_const C
  rw [zero_mul] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [hC,hj] with T hc hk
    exact mul_nonneg (exp_pos _).le (level_nonneg ⟨_,hc (j T + 1) hk⟩)
  filter_upwards [hC,hj] with T hc hk
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (level_le (hc (j T + 1) hk)) (exp_pos _).le

end Roots
end MaxwellNetwork
