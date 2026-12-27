import TreeMoment

/-! Triangular bridge increments and their uniform bounds on the unit interval. -/
noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal
namespace BridgeSpectrum
namespace Vision
namespace Lift
namespace Sew
namespace WienerTree

def tent : ℕ → Tree → ℝ → ℝ
  | 0,w,s => hat s * w []
  | n+1,w,s => if s ≤ 1/2 then √(1/2)*tent n (child false w) (2*s)
      else √(1/2)*tent n (child true w) (2-2*s)

theorem tent_ends (n : ℕ) (w : Tree) : tent n w 0 = 0 ∧ tent n w 1 = 0 := by
  induction n generalizing w with
  | zero => norm_num [tent,hat,L,R]
  | succ n ih => norm_num [tent,(ih _).1]

theorem hat_cont : Continuous hat := by
  have he : hat = fun s => if s ≤ 1/2 then 2*s else 2-2*s := by
    ext s
    unfold hat L R
    split <;> simp
  rw [he]
  apply Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
  intro s hs
  change s = 1/2 at hs
  rw [hs]; norm_num

theorem tent_cont (n : ℕ) (w : Tree) : Continuous (tent n w) := by
  induction n generalizing w with
  | zero => exact hat_cont.mul continuous_const
  | succ n ih =>
    have h₁ := ih (child false w)
    have h₂ := ih (child true w)
    change Continuous (fun s => if s ≤ 1/2 then √(1/2)*tent n (child false w) (2*s)
      else √(1/2)*tent n (child true w) (2-2*s))
    apply Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
    intro s hs
    change s = 1/2 at hs
    rw [hs]
    norm_num [(tent_ends _ _).2]

theorem tent_joint (n : ℕ) : Measurable (Function.uncurry (tent n)) := by
  induction n with
  | zero =>
    exact (hat_cont.measurable.comp measurable_snd).mul
      ((measurable_pi_apply []).comp measurable_fst)
  | succ n ih =>
    have hj (b : Bool) (f : ℝ → ℝ) (hf : Measurable f) :
        Measurable (fun z : Tree × ℝ => √(1/2)*tent n (child b z.1) (f z.2)) :=
      measurable_const.mul (ih.comp (((child_meas b).comp measurable_fst).prodMk
        (hf.comp measurable_snd)))
    exact Measurable.ite (measurableSet_le measurable_snd measurable_const)
      (hj false (fun x => 2*x) (by fun_prop)) (hj true (fun x => 2-2*x) (by fun_prop))

theorem tent_cost (n : ℕ) (w : Tree) {s : ℝ} (hs : s ∈ unitTime) :
    tent n w s ^4 ≤ cost n w := by
  induction n generalizing w s with
  | zero =>
    have hh : |hat s| ≤ 1 := by
      unfold hat L R
      rcases hs with ⟨ha,hb⟩
      rw [abs_le]
      split <;> constructor <;> linarith
    have ha := pow_le_pow_left₀ (abs_nonneg _) hh 4
    rw [Even.pow_abs (by decide : Even 4),one_pow] at ha
    rw [tent,cost,mul_pow]
    exact mul_le_of_le_one_left (by positivity) ha
  | succ n ih =>
    have hx : (√(1/2))^4 = (1:ℝ)/4 := by
      rw [show 4 = 2*2 by rfl, pow_mul,sq_sqrt (by norm_num)]
      norm_num
    obtain ⟨ha,hb⟩ := lr_mem hs
    rw [tent,cost]
    split
    · simp only [L,if_pos ‹s ≤ 1/2›] at ha
      rw [mul_pow,hx]
      linarith only [ih (child false w) ha,cost_nn n (child true w)]
    · simp only [R,if_neg ‹¬s ≤ 1/2›] at hb
      rw [mul_pow,hx]
      linarith only [ih (child true w) hb,cost_nn n (child false w)]

end WienerTree
end Sew
end Lift
end Vision
end BridgeSpectrum
