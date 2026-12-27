import MassTraceGraph

/-! The exact logarithmic law for the continuum Dirichlet trace and for every nonconstant trace level. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


variable (hn : 3 ≤ n) {r u : ℝ}

theorem trace_one_lower (hr : 0 < r) (hs : n*r^2 < 1/32) (hu : 1/4 < u) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, exp (-u/T) ≤ traceEnergy hn T r (axis (originIndex hn)) := by
  filter_upwards [self_mem_nhdsWithin,trace_exponential hn hr hu (initial_pair hn)] with T ht h
  obtain ⟨v,hv⟩ := prescribed_trial hn (r := r) ht (by norm_num : (0:ℝ) < 1/4)
    (by norm_num) (by linarith) (originIndex hn)
  refine le_csInf (show (traceSet hn T r (axis (originIndex hn))).Nonempty from ⟨_,v,hv,rfl⟩) ?_
  rintro _ ⟨w,hw,rfl⟩
  have hl := h w _ _ (hw _) (hw _)
  simpa only [axis,if_true,if_pos rfl,if_neg (Ne.symm (initial_pair hn)),sub_zero,one_pow,mul_one] using hl

theorem trace_one_upper (hs : n*r^2 < 1/32) (hu : u < 1/4) :
    Tendsto (fun T => exp (u/T) * traceEnergy hn T r (axis (originIndex hn)))
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨ρ,hp,hr,hρ⟩ := choose_width (show max u (1/16) < 1/4 from max_lt hu (by norm_num))
  have hρ' := (le_max_left _ _).trans_lt hρ
  have hr' : n*r^2 < ρ^2/2 := by linarith [le_max_right u (1/16)]
  let i := originIndex hn
  obtain ⟨C,_,hc⟩ := trial_family hn (margin_pos hp hr) i
  have h := (seam_rate hn hp hr hρ').mul_const C
  rw [zero_mul] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with T ht
    obtain ⟨v,hv⟩ := prescribed_trial hn ht hp hr hr' i
    exact mul_nonneg (exp_pos _).le ((gradient_minimum hn hv).symm ▸ sq_nonneg _)
  filter_upwards [self_mem_nhdsWithin] with T ht
  obtain ⟨v,hv,he⟩ := hc T ht
  have he' : prescribes hn r (axis i) v := by
    intro j
    filter_upwards [hv] with x hx
    exact fun hw => hx.trans (plateau_value (margin_pos hp hr) i j _ (well_bright hp hr hr' j hw))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((trace_competitor hn he').trans he) (exp_pos _).le

theorem barrier_log_law {f : ℝ → ℝ}
    (hl : ∀ v : ℝ, 1/4 < v → ∀ᶠ T : ℝ in 𝓝[>] 0, exp (-v/T) ≤ f T)
    (hu : ∀ v : ℝ, v < 1/4 → Tendsto (fun T => exp (v/T) * f T) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun T => T * log (f T)) (𝓝[>] 0) (𝓝 (-(1/4))) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    obtain ⟨v,hv,hv'⟩ := exists_between (show 1/4 < -a by linarith)
    filter_upwards [self_mem_nhdsWithin,hl v hv] with T ht h
    have ht' : 0 < T := ht
    have hp := Real.log_le_log (exp_pos _) h
    rw [Real.log_exp,div_le_iff₀ ht'] at hp
    change a < T * log (f T)
    linarith
  intro b hb
  obtain ⟨v,hv,hv'⟩ := exists_between (show -b < 1/4 by linarith)
  filter_upwards [self_mem_nhdsWithin,hl 1 (by norm_num),
    (hu v hv').eventually (gt_mem_nhds zero_lt_one)] with T ht hl' h
  have ht' : 0 < T := ht
  have hf := (exp_pos _).trans_le hl'
  have h₁ : exp (v/T) * f T < 1 := h
  have h₂ := Real.log_lt_log (mul_pos (exp_pos _) hf) h₁
  rw [Real.log_mul (exp_pos _).ne' hf.ne',Real.log_exp,Real.log_one] at h₂
  change T * log (f T) < b
  have h₃ := mul_lt_mul_of_pos_left h₂ ht'
  rw [mul_add,mul_div_cancel₀ _ ht'.ne'] at h₃
  linarith

theorem trace_one_log (hr : 0 < r) (hs : n*r^2 < 1/32) :
    Tendsto (fun T => T * log (traceEnergy hn T r (axis (originIndex hn))))
      (𝓝[>] 0) (𝓝 (-(1/4))) :=
  barrier_log_law (fun _ => trace_one_lower hn hr hs) (fun _ => trace_one_upper hn hs)

theorem log_scale {c : ℝ} (hc : 0 < c) {f : ℝ → ℝ} (hp : ∀ᶠ T in 𝓝[>] (0:ℝ), 0 < f T)
    (h : Tendsto (fun T => T * log (f T)) (𝓝[>] 0) (𝓝 (-(1/4)))) :
    Tendsto (fun T => T * log (c * f T)) (𝓝[>] 0) (𝓝 (-(1/4))) := by
  have h₀ : Tendsto (fun T : ℝ => T) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hu := (h₀.mul_const (log c)).add h
  rw [zero_mul,zero_add] at hu
  refine hu.congr' ?_
  filter_upwards [hp] with T ht
  simp only [log_mul hc.ne' ht.ne',mul_add]

end Roots
end MaxwellNetwork
