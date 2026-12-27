import MassTrial

/-! Unconditional exponential estimate for the continuous variational gap under the actual pinned Maxwell measure. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


theorem choose_width {u : ℝ} (hu : u < 1/4) : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1/2 ∧ u < ρ^2 := by
  have h : √u < 1/2 := (Real.sqrt_lt' (by norm_num : (0:ℝ) < 1/2)).mpr (by linarith)
  obtain ⟨ρ,hρ,h₁⟩ := exists_between h
  have hp := (Real.sqrt_nonneg _).trans_lt hρ
  exact ⟨ρ,hp,h₁,(Real.sqrt_lt' hp).mp hρ⟩

theorem choose_box (hn : 3 ≤ n) {ρ : ℝ} (hp : 0 < ρ) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1/4 ∧ n*r^2 < ρ^2/2 := by
  have hh : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0:ℝ) < n := by linarith
  let r := min (1/4) (ρ/(2*n))
  have hr : 0 < r := by unfold r; positivity
  refine ⟨r,hr,min_le_left _ _,?_⟩
  have h : r ≤ ρ/(2*n) := min_le_right _ _
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le h 2) hn'.le).trans_lt ?_
  rw [div_pow,← mul_div_assoc]
  apply (div_lt_div_iff₀ (by positivity) (by norm_num : (0:ℝ)<2)).mpr
  have hq := mul_lt_mul_of_pos_left (show 2 < 4*(n:ℝ) by linarith) (show 0 < (n:ℝ)*ρ^2 by positivity)
  linarith

theorem barrier_bound (hn : 3 ≤ n) {ρ : ℝ} (hp : 0 < ρ) (hr : ρ < 1/2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in 𝓝[>] 0,
      physicalGap hn T ≤ (maxwellMeasure hn T).real (angularEvent (seam n ρ)) * C := by
  let i := originIndex hn
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  obtain ⟨r,hr₀,hr₁,hr₂⟩ := choose_box hn hp
  obtain ⟨C,hC,hv⟩ := trial_family hn (margin_pos hp hr) i
  refine ⟨C*(8*n),by positivity,?_⟩
  have h : 1/(2*(n:ℝ)) < 1/(n:ℝ) := one_div_lt_one_div_of_lt hn' (by linarith)
  filter_upwards [self_mem_nhdsWithin,(well_limit hn hr₀ hr₁ i).eventually (lt_mem_nhds h)]
    with T ht hm
  have ht' : 0 < T := ht
  obtain ⟨v,hv',he⟩ := hv T ht'
  have hs := plateau_variance hn ht' hp hr hr₂ (initial_pair hn) v hv'
  have hl : 1/(8*(n:ℝ)) ≤ BridgeSpectrum.variance (inclusion hn T) (constantMode hn ht') v := by
    rw [show 1/(8*(n:ℝ)) = 1/(2*(n:ℝ))/4 by ring]
    exact (div_le_div_of_nonneg_right (le_of_lt hm) (by norm_num : (0:ℝ) ≤ 4)).trans hs
  have hu : physicalGap hn T * BridgeSpectrum.variance (inclusion hn T) (constantMode hn ht') v ≤
      energy (inclusion hn T) v := by
    rw [gap_value hn ht']
    exact (domain_optimal hn ht').1 v
  have hx := (mul_le_mul_of_nonneg_left hl (physical_poincare hn ht').1).trans (hu.trans he)
  rw [← mul_div_assoc,mul_one] at hx
  rw [← mul_assoc]
  exact (div_le_iff₀ (by positivity : 0 < 8*(n:ℝ))).mp hx

theorem physical_exponential_upper (hn : 3 ≤ n) {u : ℝ} (hu : u < 1/4) :
    Tendsto (fun T => exp (u/T) * physicalGap hn T) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨ρ,hp,hr,hs⟩ := choose_width hu
  obtain ⟨C,_,hC⟩ := barrier_bound hn hp hr
  have h := (seam_rate hn hp hr hs).mul_const C
  rw [zero_mul] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with T ht
    exact mul_nonneg (exp_pos _).le (physical_poincare hn (show 0 < T from ht)).1
  filter_upwards [hC] with T ht
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ht (exp_pos _).le

theorem physical_gap_limit (hn : 3 ≤ n) :
    Tendsto (physicalGap hn) (𝓝[>] 0) (𝓝 0) := by
  simpa only [zero_div,exp_zero,one_mul] using
    physical_exponential_upper hn (by norm_num : (0:ℝ) < 1/4)

end Roots
end MaxwellNetwork
