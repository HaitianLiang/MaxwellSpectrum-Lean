import TreePath

/-! Convergence of the finite dyadic covariance to the Brownian bridge kernel. -/
noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal
namespace BridgeSpectrum
namespace Vision
namespace Lift
namespace Sew
namespace WienerTree

def cov : ℕ → ℝ → ℝ → ℝ
  | 0,_,_ => 0
  | n+1,s,u => hat s * hat u/4 + cov n (L s) (L u)/2 + cov n (R s) (R u)/2

theorem zero_side (n : ℕ) (x : ℝ) : cov n 0 x = 0 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [cov,show hat 0 = 0 by norm_num [hat,L,R],
      show L 0 = 0 by norm_num [L],show R 0 = 0 by norm_num [R],ih,ih]
    ring

theorem cov_error (n : ℕ) {s u : ℝ} (hs : s ∈ unitTime) (hu : u ∈ unitTime) :
    |cov n s u - block s u| ≤ (1/2:ℝ)^n := by
  induction n generalizing s u with
  | zero =>
    rw [cov,pow_zero,block,abs_le]
    rcases hs with ⟨ha,hb⟩
    rcases hu with ⟨hc,hd⟩
    have h := mul_le_one₀ hb hc hd
    constructor <;> linarith [min_le_left s u,le_min ha hc,mul_nonneg ha hc]
  | succ n ih =>
    obtain ⟨ha,hb⟩ := lr_mem hs
    obtain ⟨hc,hd⟩ := lr_mem hu
    rw [cov,split_block hs hu,pow_succ]
    have hz : ∀ x : ℝ, x ∈ unitTime → block 0 x = 0 :=
      fun x hx => by rw [block,min_eq_left hx.1,zero_mul,sub_zero]
    by_cases h : s ≤ 1/2
    · have hr : R s = 0 := if_pos h
      rw [hr,zero_side,hz _ hd]
      rw [abs_le]
      constructor <;> linarith [(abs_le.mp (ih ha hc)).1,(abs_le.mp (ih ha hc)).2]
    · have hl : L s = 0 := if_neg h
      rw [hl,zero_side,hz _ hc,abs_le]
      constructor <;> linarith [(abs_le.mp (ih hb hd)).1,(abs_le.mp (ih hb hd)).2]

theorem cov_limit {s u : ℝ} (hs : s ∈ unitTime) (hu : u ∈ unitTime) :
    Tendsto (fun n => cov n s u) atTop (𝓝 (block s u)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun n => by rw [Real.dist_eq]; exact cov_error n hs hu)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))

variable {k : ℕ}

def form (n : ℕ) (u c : Fin k → ℝ) :=
  ∑ i, ∑ j, c i * c j * cov n (u i) (u j)

theorem form_limit (u c : Fin k → ℝ) (hu : ∀ i, u i ∈ unitTime) :
    Tendsto (fun n => form n u c) atTop (𝓝 (pinVar u c)) := by
  unfold form pinVar
  exact tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun j _ =>
    (cov_limit (hu i) (hu j)).const_mul (c i*c j)

theorem form_step (n : ℕ) (u c : Fin k → ℝ) :
    form (n+1) u c = coord (hat ∘ u) c ^ 2 * (1/4) +
      (form n (L ∘ u) (halfC c) + form n (R ∘ u) (halfC c)) := by
  simp only [form,coord,sq,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have e : halfC c i * halfC c j = 1/2*(c i*c j) := by
    rw [halfC,halfC,mul_mul_mul_comm,mul_self_sqrt (by norm_num)]
  simp only [cov,Function.comp_apply,e]
  ring

end WienerTree
end Sew
end Lift
end Vision
end BridgeSpectrum
