import RootExponent
import RootMultiplicity

/-! All moving positive graph indices have logarithmic barrier 1/4. The leakage condition follows from subexponential loss. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open BridgeSpectrum

variable {α : ℝ} (ha : 0 < α) {d : ℝ → Coord n} {k : ℝ → ℕ}

def scaled (ha : 0 < α) (t : ℝ) (d : Coord n) : Graph n (n*n) :=
  if ht : 0 < t then network (scale_pos ha ht) t d else network one_pos t d

theorem base_limit (hn : 0 < n) (hα : 0 < α) :
    Tendsto (fun t : ℝ => t*log (n * scale α t)) (𝓝[>] 0) (𝓝 (-(1:ℝ)/4)) := by
  have h₀ : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h₁ : Tendsto (fun t : ℝ => log t*t) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.rpow_one] using (tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one)
  have h := (((h₀.mul_const (log n + log α)).add (h₁.const_mul (-(3:ℝ)/2)))).sub_const (1/4)
  simp only [zero_mul,mul_zero,add_zero,zero_sub,neg_div] at h ⊢
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  rw [Real.log_mul (by positivity) (scale_pos hα ht').ne',scale,
    Real.log_mul (by positivity) (by positivity),Real.log_mul hα.ne' (by positivity),
    Real.log_rpow ht',Real.log_exp]
  field_simp
  ring

theorem moving_barrier (hn : 2 ≤ n)
    (hd : Tendsto d (𝓝[>] 0) (𝓝 0))
    (hk : ∀ᶠ t : ℝ in 𝓝[>] 0, 2 ≤ k t ∧ k t ≤ n) :
    Tendsto (fun t => t*log ((scaled ha t (d t)).gamma (k t)))
      (𝓝[>] 0) (𝓝 (-(1:ℝ)/4)) := by
  let r := fun t => ‖d t‖
  have hr : Tendsto r (𝓝[>] 0) (𝓝 0) := by simpa [r] using hd.norm
  have hh := base_limit (n := n) (by omega) ha
  have hl := hh.add ((hr.const_mul (-2)).sub (hr.pow 2))
  have hu := hh.add (hr.const_mul 2)
  simp only [mul_zero,zero_pow (by decide : 2 ≠ 0),sub_zero,add_zero] at hl hu
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0,
      t*log (n*scale α t) + (-2*r t-r t^2) ≤ t*log ((scaled ha t (d t)).gamma (k t)) ∧
      t*log ((scaled ha t (d t)).gamma (k t)) ≤ t*log (n*scale α t) + 2*r t := by
    filter_upwards [self_mem_nhdsWithin,hk] with t ht h
    have ht' : 0 < t := ht
    rw [scaled,dif_pos ht']
    exact log_bounds (scale_pos ha ht') ht' h.1 h.2 (fun i => norm_le_pi_norm (d t) i)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu (he.mono fun _ h => h.1)
    (he.mono fun _ h => h.2)

theorem decay {f : ℝ → ℝ} {q : ℝ} (hq : q < 0)
    (hf : ∀ᶠ t in 𝓝[>] 0, 0 < f t)
    (hl : Tendsto (fun t => t*log (f t)) (𝓝[>] 0) (𝓝 q)) :
    Tendsto f (𝓝[>] 0) (𝓝 0) := by
  have hz : Tendsto (fun t : ℝ => q/2/t) (𝓝[>] 0) atBot := by
    simp_rw [div_eq_mul_inv]
    exact tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg (by linarith)
  have ht : Tendsto (fun t => log (f t)) (𝓝[>] 0) atBot := by
    refine tendsto_atBot_mono' _ ?_ hz
    filter_upwards [self_mem_nhdsWithin,hl.eventually (gt_mem_nhds (show q < q/2 by linarith))]
      with t ht he
    exact (le_div_iff₀ (show 0 < t from ht)).mpr (by rw [mul_comm]; exact he.le)
  exact (Real.tendsto_exp_atBot.comp ht).congr' (hf.mono fun t h => Real.exp_log h)

theorem leakage (hn : 2 ≤ n) (hd : Tendsto d (𝓝[>] 0) (𝓝 0)) {b : ℝ → ℝ}
    (hp : ∀ᶠ t in 𝓝[>] 0, 0 < b t)
    (hb : Tendsto (fun t => t*log (b t)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun t => b t*(scaled ha t (d t)).gamma n) (𝓝[>] 0) (𝓝 0) := by
  have h := moving_barrier ha hn hd (k := fun _ => n) (Eventually.of_forall fun _ => ⟨hn,le_rfl⟩)
  have hpos (t) := (scaled ha t (d t)).gamma_pos hn le_rfl
  apply decay (q := -(1:ℝ)/4) (by norm_num) (hp.mono fun t h => mul_pos h (hpos t))
  have he := hb.add h
  rw [zero_add] at he
  refine he.congr' (hp.mono fun t ht => ?_)
  dsimp only
  rw [Real.log_mul ht.ne' (hpos t).ne',mul_add]

variable {D H : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {L : ℝ → D →L[ℝ] H}
    {b δ : ℝ → ℝ}

theorem moving_spectrum (hn : 2 ≤ n) (hd : Tendsto d (𝓝[>] 0) (𝓝 0))
    (hk : ∀ᶠ t : ℝ in 𝓝[>] 0, 1 ≤ k t ∧ k t < n)
    (C : ∀ᶠ t : ℝ in 𝓝[>] 0, Nonempty (Comparison (L t).toLinearMap (energy (L t))
      (scaled ha t (d t)).q (δ t) (b t)))
    (hδ : Tendsto δ (𝓝[>] 0) (𝓝 0))
    (hb : Tendsto (fun t => t*log (b t)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun t => lowValue (L t) (k t) / (scaled ha t (d t)).gamma (k t+1))
      (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun t => t * log (lowValue (L t) (k t))) (𝓝[>] 0) (𝓝 (-(1:ℝ)/4)) := by
  have h := leakage ha hn hd (C.mono fun _ h => h.some.b0) hb
  have hr := Graph.moving_index hk C hδ h
  refine ⟨hr,?_⟩
  have hg := moving_barrier ha hn hd (k := fun t => k t+1) (hk.mono fun t h =>
    ⟨Nat.succ_le_succ h.1,h.2⟩)
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have he := (ht.mul (hr.log one_ne_zero)).add hg
  rw [zero_mul,zero_add] at he
  refine he.congr' ?_
  filter_upwards [hk,hr.eventually (lt_mem_nhds zero_lt_one)] with t h1 h2
  have gp := (scaled ha t (d t)).gamma_pos (Nat.succ_le_succ h1.1) h1.2
  have p : 0 < lowValue (L t) (k t) := by simpa using (lt_div_iff₀ gp).mp h2
  rw [Real.log_div p.ne' gp.ne']
  ring

end Roots
end MaxwellNetwork
