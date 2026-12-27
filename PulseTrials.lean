import PulsePlanes

/-! The explicit n-dimensional space of angular plateaux satisfies the exterior test uniformly over all its nonzero linear combinations. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


theorem pulse_trial (hn : 3 ≤ n) {T : ℝ} (ht : 0 < T)
    {ρ : ℝ} {v : Fin n → formDomain hn T}
    (hv : ∀ i, ⇑(inclusion hn T (v i)) =ᵐ[maxwellMeasure hn T] (fun x => plateau ρ i x.val))
    (a : Vertices n) :
    ‖pulseMap hn T (inclusion hn T (synthesis v a))‖^2 ≤
      ‖a‖^2 * (n*(maxwellMeasure hn T).real (exterior n 1)) := by
  haveI := maxwell_probability hn ht
  let μ := maxwellMeasure hn T
  let F := (pulseMap hn T).comp (inclusion hn T)
  have h (i : Fin n) : ‖F (v i)‖^2 ≤ μ.real (exterior n 1) := by
    change ‖pulseRestrict μ (exterior n (pulseRadius T)) (inclusion hn T (v i))‖^2 ≤ _
    rw [pulseRestrict_eq _ _ (hv i)]
    have hi : Integrable (fun x : State n => (plateau ρ i x.val)^2) μ :=
      ((Lp.memLp _).integrable_sq.congr ((hv i).mono fun x hx => congrArg (· ^2) hx))
    refine (integral_mono hi.restrict (integrable_const (1:ℝ)) fun z =>
      pow_le_one₀ (plateau_range _ _ _).1 (plateau_range _ _ _).2).trans ?_
    rw [setIntegral_const,smul_eq_mul,mul_one]
    exact measureReal_mono (fun z hz => (pulseRadius_large ht).trans hz)
  have hs := sum_le_sum (s := Finset.univ) fun i _ => h i
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  change ‖F (∑ i, a i • v i)‖^2 ≤ _
  rw [map_sum,PiLp.norm_sq_eq_of_L2 (x := a)]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _).trans ?_
  simp only [map_smul,norm_smul]
  exact (sum_mul_sq_le_sq_mul_sq _ _ _).trans
    (mul_le_mul_of_nonneg_left hs (sum_nonneg fun _ _ => sq_nonneg _))

theorem pulse_trial_small (hn : 3 ≤ n) {m : ℝ} (hm : 0 < m) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, (n:ℝ)*(maxwellMeasure hn T).real (exterior n 1) <
      exp (-(1/8)/T)*m := by
  have h := (spatial_tail_decay hn zero_le_one
    (by norm_num : (1:ℝ)/8 < (3/2)*1^2)).const_mul (n:ℝ)
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds hm)] with T hT
  rw [neg_div,exp_neg,← div_eq_inv_mul,lt_div_iff₀ (exp_pos _)]
  exact lt_of_eq_of_lt (by ac_rfl) hT

theorem pulse_synthesis (hn : 3 ≤ n) {T m E : ℝ} (ht : 0 < T)
    (v : Fin n → formDomain hn T) (hm : 0 < m)
    (hs : (n:ℝ)*(maxwellMeasure hn T).real (exterior n 1) < exp (-(1/8)/T)*m)
    {ρ : ℝ} (hq : ∀ i, ⇑(inclusion hn T (v i)) =ᵐ[maxwellMeasure hn T] (fun x => plateau ρ i x.val))
    (hv : ∀ a, m * ‖a‖^2 ≤ ‖inclusion hn T (synthesis v a)‖^2)
    (he : ∑ i, energy (inclusion hn T) (v i) ≤ E)
    {k : ℕ} (hk : k ≤ n) :
    E / m ∈ pulseBounds hn T k := by
  have hp : 0 ≤ E := le_trans (sum_nonneg fun _ _ => energy_positive _ _ _) he
  have hi : Function.Injective (synthesis v) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    by_contra h
    have h' := hv a
    rw [ha,map_zero,norm_zero,zero_pow (by decide : 2 ≠ 0)] at h'
    exact (not_le.mpr (mul_pos hm (pow_pos (norm_pos_iff.mpr h) 2))) h'
  refine ⟨by positivity,(synthesis v).comp (pad n k),hi.comp (pad_injective hk),?_,?_⟩
  · intro x
    let a := pad n k x
    refine (combination_cost hn v a).trans ?_
    calc
      _ ≤ ‖a‖^2 * E := mul_le_mul_of_nonneg_left he (sq_nonneg _)
      _ = E/m * (m * ‖a‖^2) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hv a) (by positivity)
  intro x hx
  let a := pad n k x
  have ha : a ≠ 0 := fun h => hx (pad_injective hk (by rwa [map_zero]))
  refine (pulse_trial hn ht hq a).trans_lt ((mul_lt_mul_of_pos_left hs
    (pow_pos (norm_pos_iff.mpr ha) 2)).trans_le ?_)
  rw [mul_left_comm,mul_comm (‖a‖^2)]
  exact mul_le_mul_of_nonneg_left (hv a) (exp_pos _).le

end Roots
end MaxwellNetwork
