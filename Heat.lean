import Evolution
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Short-time continuity, exponential action on a mode, and the full
uniform-in-time norm comparison from the local estimates. -/
noncomputable section
open Filter
open scoped Topology RealInnerProductSpace
namespace BridgeSpectrum
variable {H D K : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] {s t r : ℝ}
  [CompleteSpace H] [CompleteSpace D]

namespace Form
variable (Q : Form D H)

theorem iterate_displacement (hs : 0 < s) (n : ℕ) (x : D) :
    ‖Q.L x-(Q.R hs ^ n) (Q.L x)‖^2 ≤ n*s*Q.q x := by
  induction n with
  | zero => simp
  | succ n ih =>
    let z := (Q.R hs ^ n) (Q.L x)
    have h := Q.minimizer hs z x
    have hp : 0 ≤ Q.cost s z (Q.solve hs z) :=
      add_nonneg (sq_nonneg _) (mul_nonneg hs.le (Q.pos _))
    change _ + _ ≤ ‖Q.L x-z‖^2+s*Q.q x at h
    change ‖Q.L x-z‖^2 ≤ _ at ih
    rw [pow_succ' (Q.R hs),ContinuousLinearMap.mul_apply,Nat.cast_succ]
    change ‖Q.L x-Q.R hs z‖^2 ≤ _
    linarith

theorem euler_apply (ht : 0 < t) (z : H) :
    Tendsto (fun j => Q.euler ht j z) atTop (𝓝 (Q.heat ht z)) := by
  have h : Continuous (fun F : H →L[ℝ] H => F z) := by fun_prop
  exact (h.tendsto _).comp (Q.euler_tendsto ht)

theorem displacement (ht : 0 < t) (x : D) :
    ‖Q.heat ht (Q.L x) - Q.L x‖ ≤ Real.sqrt (t*Q.q x) := by
  rw [norm_sub_rev]
  apply Real.le_sqrt_of_sq_le
  have hc := ((tendsto_const_nhds (x := Q.L x)).sub (Q.euler_apply ht (Q.L x))).norm.pow 2
  refine le_of_tendsto hc (Eventually.of_forall fun j => ?_)
  have h := Q.iterate_displacement (step_pos ht j) (mesh j) x
  rw [mul_div_cancel₀ _ (mesh_pos j).ne'] at h
  exact h

theorem strong_zero (hd : DenseRange Q.L) (z : H) {ε : ℝ} (he : 0 < ε) :
    ∃ a > (0:ℝ), ∀ t : ℝ, ∀ ht : 0 < t, t < a → ‖Q.heat ht z-z‖ < ε := by
  obtain ⟨x,hx⟩ := hd.exists_dist_lt z (show 0 < ε/4 by positivity)
  rw [dist_eq_norm] at hx
  have hp : 0 ≤ Q.q x := Q.pos x
  refine ⟨(ε/2)^2/(1+Q.q x),by positivity,?_⟩
  intro t ht hta
  have hb : Real.sqrt (t*Q.q x) < ε/2 := by
    apply (Real.sqrt_lt (by positivity) (by positivity)).mpr
    have h := (lt_div_iff₀ (by positivity : 0 < 1+Q.q x)).mp hta
    linarith
  have hψ := (Q.heat ht).le_opNorm (z-Q.L x)
  have h₁ := hψ.trans (mul_le_of_le_one_left (norm_nonneg _) (Q.heat_contract ht))
  rw [map_sub] at h₁
  have h₂ := Q.displacement ht x
  have h₃ := norm_add_le (Q.heat ht z-Q.heat ht (Q.L x)) (Q.heat ht (Q.L x)-Q.L x)
  rw [sub_add_sub_cancel] at h₃
  have h₄ := norm_sub_le (Q.heat ht z-Q.L x) (z-Q.L x)
  rw [sub_sub_sub_cancel_right] at h₄
  linarith

theorem scalar_response (ht : 0 < t) (hr : 0 ≤ r) {x : D}
    (he : ∀ y, Q.B x y = r*⟪Q.L x,Q.L y⟫) :
    Q.R ht (Q.L x) = (1+t*r)⁻¹ • Q.L x := by
  have h : (1+t*r) • Q.solve ht (Q.L x) - x = 0 := by
    apply Q.uniqueness ht
    intro y
    have hw := Q.weak ht (Q.L x) y
    change ⟪Q.L (Q.solve ht (Q.L x)),Q.L y⟫ + _ = _ at hw
    simp only [map_sub,map_smul,inner_sub_left,real_inner_smul_left,
      ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,he y]
    linear_combination (1+t*r) * hw
  have hy := congrArg Q.L (sub_eq_zero.mp h)
  rw [map_smul] at hy
  exact (eq_inv_smul_iff₀ (by positivity : (1:ℝ)+t*r ≠ 0)).mpr hy

theorem exponential (ht : 0 < t) (hr : 0 ≤ r) {x : D}
    (he : ∀ y, Q.B x y = r*⟪Q.L x,Q.L y⟫) :
    Q.heat ht (Q.L x) = Real.exp (-(t*r)) • Q.L x := by
  have hm : Tendsto mesh atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_id
    intro j
    change j ≤ 4 * 2^j
    have h := Nat.lt_two_pow_self (n := j)
    omega
  have hpow (j k : ℕ) :
      (Q.R (step_pos ht j)^k) (Q.L x) = ((1+(t*r)/(mesh j:ℝ))⁻¹ ^ k) • Q.L x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ' (Q.R _),ContinuousLinearMap.mul_apply,ih,map_smul,
        Q.scalar_response _ hr he,smul_smul, pow_succ _ k,div_mul_eq_mul_div]
  apply tendsto_nhds_unique (Q.euler_apply ht (Q.L x))
  have hy := ((tendsto_one_plus_div_pow_exp (t*r)).comp hm).inv₀ (Real.exp_pos _).ne'
  rw [Real.exp_neg]
  refine (hy.smul_const _).congr' (Eventually.of_forall fun j => ?_)
  simp only [Function.comp_apply, euler, hpow, inv_pow]

end Form

theorem boundR_mono {d x y : ℝ} (hd : 0 ≤ d) (hxy : x ≤ y) :
    boundR d x ≤ boundR d y := by
  unfold boundR penalty
  have hp : 0 ≤ d + Real.sqrt x := add_nonneg hd (Real.sqrt_nonneg x)
  gcongr

variable [CompleteSpace K]

/-- Operator norm, uniform in the whole window t ≥ t₀. -/
theorem uniform_heat {ι : Type*} {l : Filter ι}
    (F : ι → Form D H) (Q : ι → Form K H) (d a t₀ : ι → ℝ)
    (ht : ∀ᶠ z in l, 0 < t₀ z)
    (C : ∀ᶠ z in l, ∃ c : Comparison (F z).L.toLinearMap (F z).q (Q z).q (d z) (a z),
                          ∀ u, (Q z).L u = c.J u)
    (hd : Tendsto d l (𝓝 0)) (hb : Tendsto (fun z => a z / t₀ z) l (𝓝 0)) :
    ∀ ε > (0:ℝ), ∀ᶠ z in l, ∀ t : ℝ, t₀ z ≤ t → ∀ h : 0 < t,
      ‖(F z).heat h - (Q z).heat h‖ < ε := by
  intro ε hε
  have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ)<1)).const_mul 160
  rw [mul_zero] at hp
  obtain ⟨j,hj⟩ := (hp.eventually (gt_mem_nhds (half_pos hε))).exists
  change 160*(1/2:ℝ)^j < ε/2 at hj
  have hu : Tendsto (fun z => mesh j * boundR (d z) (a z/(t₀ z/(mesh j:ℝ)))) l (𝓝 0) := by
    have hh := continuous_boundR.continuousAt.tendsto.comp
      (hd.prodMk_nhds (hb.mul_const (mesh j : ℝ)))
    have hconv : Tendsto (fun z => boundR (d z) (a z / t₀ z * mesh j)) l (𝓝 0) := by
      simpa [Function.comp_def,boundR_zero] using hh
    convert hconv.const_mul (mesh j:ℝ) using 1
    · funext z
      rw [div_div_eq_mul_div,div_mul_eq_mul_div]
    · simp
  filter_upwards [C,ht,hu.eventually (gt_mem_nhds (half_pos hε))] with z hz ht₀ hδ
  obtain ⟨c,hc⟩ := hz
  intro t htime h
  have hcmp : a z/(t/(mesh j:ℝ)) ≤ a z/(t₀ z/(mesh j:ℝ)) :=
    div_le_div_of_nonneg_left c.b0.le (step_pos ht₀ j)
      (div_le_div_of_nonneg_right htime (mesh_pos _).le)
  apply (heat_error c hc h j).trans_lt
  have hm := mul_le_mul_of_nonneg_left (boundR_mono c.d0 hcmp) (mesh_pos j).le
  linarith

end BridgeSpectrum
