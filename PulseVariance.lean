import PulseCut

/-! A uniform variance bound on the fixed compact trial, including the loss of well mass under the cutoff. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


def pulseWell (r : ℝ) (i : Fin n) := well r i \ exterior n 1

theorem pulse_well_mass (hn : 3 ≤ n) {r : ℝ} (hr : 0 < r) (hs : r ≤ 1/4) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, ∀ i : Fin n, 1/(2*(n:ℝ)) ≤ (maxwellMeasure hn T).real (pulseWell r i) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have hu := spatial_tail_decay hn zero_le_one (by norm_num : (0:ℝ)< (3/2)*1^2)
  simp only [zero_div,exp_zero,one_mul] at hu
  apply eventually_all.mpr
  intro i
  have h := (well_limit hn hr hs i).sub hu
  rw [sub_zero] at h
  have h' : 1/(2*(n:ℝ)) < 1/(n:ℝ) := one_div_lt_one_div_of_lt hn' (by linarith)
  filter_upwards [self_mem_nhdsWithin,h.eventually (le_mem_nhds h')] with T ht hh
  haveI := maxwell_probability hn (show 0 < T from ht)
  have hx : well r i ⊆ pulseWell r i ∪ exterior n 1 := by
    intro x hx
    by_cases hy : x ∈ exterior n 1
    · exact Or.inr hy
    exact Or.inl ⟨hx,hy⟩
  exact hh.trans (sub_le_iff_le_add.mpr ((measureReal_mono hx).trans (measureReal_union_le _ _)))

theorem pulse_variance (hn : 3 ≤ n) {ρ : ℝ} (hp : 0 < ρ) (hr : ρ < 1/2)
    {i j : Fin n} (hij : i ≠ j) :
    ∀ᶠ T : ℝ in 𝓝[>] 0,
      1/(8*(n:ℝ)) ≤ physicalVariance hn T (truncated ρ i 1) := by
  obtain ⟨r,hr₀,hr₁,hr₂⟩ := choose_box hn hp
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  filter_upwards [self_mem_nhdsWithin,pulse_well_mass hn hr₀ hr₁] with T ht hm
  have ht' : 0 < T := ht
  haveI := maxwell_probability hn ht'
  let μ := maxwellMeasure hn T
  let f := truncated ρ i 1
  let a := ∫ z, f z.val ∂μ
  have hf : MemLp (fun z : State n => f z.val) 2 μ :=
    entry_mem hn ht' (truncated_smooth ρ i zero_lt_one) none
  have hi : Integrable (fun z : State n => (f z.val-a)^2) μ :=
    (hf.sub (memLp_const a)).integrable_sq
  have h (k : Fin n) :
      1/(2*(n:ℝ)) * ((if k=i then (1:ℝ) else 0)-a)^2 ≤ physicalVariance hn T f := by
    let S := pulseWell r k
    have hS : MeasurableSet S := (well_meas hn r k).diff (exterior_meas _ _)
    let c := ((if k=i then (1:ℝ) else 0)-a)^2
    refine (mul_le_mul_of_nonneg_right (hm k) (sq_nonneg _)).trans (le_trans
      (le_of_eq ?_) (integral_mono ((integrable_const c).indicator hS) hi ?_))
    · rw [integral_indicator hS,setIntegral_const,smul_eq_mul]
    intro x
    change S.indicator (fun _ => c) x ≤ (f x.val - a)^2
    by_cases hx : x ∈ S
    · have hs : ‖x.val.2‖ < 1 := not_le.mp hx.2
      rw [Set.indicator_of_mem hx,show f x.val = _ from
        (show f x.val = if k=i then (1:ℝ) else 0 by
          rw [show f = truncated ρ i 1 from rfl,truncated,Pi.mul_apply,pulse_cut_one hs,
            mul_one,plateau_value (margin_pos hp hr) i k _ (well_bright hp hr hr₂ k hx.1)])]
    rw [Set.indicator_of_not_mem hx]
    exact sq_nonneg _
  have h₁ := h i
  have h₂ := h j
  rw [if_pos rfl] at h₁
  rw [if_neg hij.symm] at h₂
  rw [show 1/(8*(n:ℝ)) = 1/(2*(n:ℝ))*(1/4) by ring]
  change _ ≤ physicalVariance hn T f
  rcases le_total a (1/2) with ha|ha
  · exact le_trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)) h₁
  exact le_trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)) h₂

end Roots
end MaxwellNetwork
