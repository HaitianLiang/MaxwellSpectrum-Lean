import TreeTent

/-! The almost surely uniformly convergent series has an everywhere continuous, jointly measurable version. -/
noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal
namespace BridgeSpectrum
namespace Vision
namespace Lift
namespace Sew
namespace WienerTree

def clip (s : ℝ) := max 0 (min 1 s)
theorem clip_mem (s : ℝ) : clip s ∈ unitTime :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
theorem clip_eq {s : ℝ} (hs : s ∈ unitTime) : clip s = s := by
  rw [clip,min_eq_right hs.2,max_eq_right hs.1]

def size (w : Tree) (n : ℕ) := √(√(cost n w))

theorem fourth_root (x : ℝ) : √(√(x^4)) = |x| := by
  rw [show 4 = 2*2 by rfl,pow_mul,sqrt_sq (sq_nonneg _),sqrt_sq_eq_abs]

theorem sizes {w : Tree} (hw : w ∈ tame) : Summable (size w) := by
  apply Summable.of_norm_bounded_eventually (fun n => (9/10:ℝ)^n)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [show ∀ᶠ n in atTop, w ∉ spike n from hw] with n hn
  have h := sqrt_le_sqrt (sqrt_le_sqrt (lt_of_not_ge
    (show ¬((9/10:ℝ)^n)^4 ≤ cost n w from hn)).le)
  rw [fourth_root,abs_of_nonneg (by positivity)] at h
  rw [size,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]
  exact h

theorem tent_norm (w : Tree) (n : ℕ) (s : ℝ) (hs : s ∈ unitTime) :
    ‖tent n w s‖ ≤ size w n := by
  rw [Real.norm_eq_abs,← fourth_root]
  exact sqrt_le_sqrt (sqrt_le_sqrt (tent_cost n w hs))

open Classical in
def bridge (w : Tree) (s : ℝ) := if w ∈ tame then ∑' n, tent n w (clip s) else 0

theorem bridge_cont (w : Tree) : Continuous (bridge w) := by
  classical
  change Continuous (fun s => bridge w s)
  by_cases hw : w ∈ tame
  · simp only [bridge,if_pos hw]
    exact (continuousOn_tsum (f := fun n => tent n w)
      (fun n => (tent_cont _ _).continuousOn) (sizes hw) (tent_norm w)).comp_continuous
        (show Continuous clip by unfold clip; fun_prop) clip_mem
  · simp only [bridge,if_neg hw]; exact continuous_const

def stage (n : ℕ) (w : Tree) (s : ℝ) := ∑ k ∈ Finset.range n, tent k w s

theorem stage_joint (n : ℕ) : Measurable (Function.uncurry (stage n)) :=
  Finset.measurable_sum (Finset.range n) (fun k _ => tent_joint k)

theorem stage_limit {w : Tree} (hw : w ∈ tame) {s : ℝ} (hs : s ∈ unitTime) :
    Tendsto (fun n => stage n w s) atTop (𝓝 (bridge w s)) := by
  rw [bridge,if_pos hw,clip_eq hs]
  exact (Summable.of_norm_bounded (size w) (sizes hw) (fun n => tent_norm w n s hs)).hasSum.tendsto_sum_nat

theorem bridge_joint : Measurable (Function.uncurry bridge) := by
  classical
  let F (n : ℕ) (z : Tree × ℝ) :=
    if z.1 ∈ tame then stage n z.1 (clip z.2) else 0
  apply measurable_of_tendsto_metrizable (f := F)
  · intro n
    exact Measurable.ite (measurable_fst tame_meas)
      ((stage_joint n).comp (measurable_fst.prodMk
        ((show Continuous clip by unfold clip; fun_prop).measurable.comp measurable_snd)))
      measurable_const
  apply tendsto_pi_nhds.mpr
  rintro ⟨w,s⟩
  by_cases hw : w ∈ tame
  · simpa only [F,Function.uncurry,bridge,if_pos hw,clip_eq (clip_mem s)]
      using stage_limit hw (clip_mem s)
  · simp only [F,Function.uncurry,bridge,if_neg hw]; exact tendsto_const_nhds

theorem bridge_ends (w : Tree) : bridge w 0 = 0 ∧ bridge w 1 = 0 := by
  have ha := clip_eq (show (0:ℝ) ∈ unitTime by constructor <;> norm_num)
  have hb := clip_eq (show (1:ℝ) ∈ unitTime by constructor <;> norm_num)
  simp [bridge,ha,hb,(tent_ends _ _).1,(tent_ends _ _).2]

end WienerTree
end Sew
end Lift
end Vision
end BridgeSpectrum
