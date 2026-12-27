import ArcNode

/-! The paired Gaussian translations realize a linear endpoint variation supported exactly in a terminal dyadic interval. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


def arcDist (b : Bool) (u : ℝ) := if b then 1-u else u
def arcRamp (m : ℕ) (b : Bool) (u : ℝ) := max 0 (1-2^m * arcDist b u)
def arcAdjust (m : ℕ) (b : Bool) (u : ℝ) := arcRamp m b u - (1-arcDist b u)

theorem arc_adjust_rec (m : ℕ) (b : Bool) (u : ℝ) :
    arcAdjust (m+1) b u = -hat u/2 + arcAdjust m false (if b then R u else L u) := by
  have h : (1:ℝ) ≤ 2^m := one_le_pow₀ (by norm_num)
  cases b
  · by_cases hu : u ≤ 1/2
    · simp only [arcAdjust,arcRamp,arcDist,Bool.false_eq_true,if_false,L,R,hat,if_pos hu,pow_succ,
        show (2:ℝ)^m * 2 * u = 2^m*(2*u) by ring]
      ring
    have hx : 1- (2:ℝ)^(m+1)*u ≤ 0 := by rw [pow_succ]; nlinarith
    simp only [arcAdjust,arcRamp,arcDist,L,R,hat,Bool.false_eq_true,if_true,if_false,if_neg hu,max_eq_left hx]
    norm_num
    ring
  by_cases hu : u ≤ 1/2
  · have hx : 1- (2:ℝ)^(m+1)*(1-u) ≤ 0 := by rw [pow_succ]; nlinarith
    simp only [arcAdjust,arcRamp,arcDist,L,R,hat,Bool.false_eq_true,if_true,if_false,if_pos hu,max_eq_left hx]
    norm_num
    ring
  simp only [arcAdjust,arcRamp,arcDist,Bool.false_eq_true,if_false,if_true,L,R,hat,if_neg hu,
    pow_succ,show (2:ℝ)^m*2*(1-u) = 2^m*(2-2*u) by ring]
  ring

theorem arc_stage_join (k : ℕ) (w : Tree) (u : ℝ) :
    stage (k+1) w u = hat u*w [] + (√(1/2)*stage k (child false w) (L u) +
      √(1/2)*stage k (child true w) (R u)) := by
  have he : joinTree (arcSplit w) = w := by
    ext j; rcases j with _|⟨(_|_),_⟩ <;> rfl
  exact (congrArg (fun z => stage (k+1) z u) he.symm).trans (stage_join _ (arcSplit w) _)

theorem arc_adjust_stage (m k : ℕ) (hk : m ≤ k) (b : Bool) (s : ℝ) (w : Tree)
    {u : ℝ} (hu : u ∈ unitTime) :
    stage k ((arcTree m b).step s w) u = stage k w u + s * arcAdjust m b u := by
  induction m generalizing k b s w u with
  | zero =>
    have hx : 0 ≤ 1-arcDist b u := by cases b <;> simp [arcDist] <;> linarith [hu.1,hu.2]
    rw [arcAdjust,arcRamp,pow_zero,one_mul,max_eq_right hx,sub_self,mul_zero,add_zero]
    rfl
  | succ m ih =>
    cases k with
    | zero => omega
    | succ k =>
      have he : √(1/2) * √2 = 1 := by rw [← sqrt_mul (by norm_num)]; norm_num
      obtain ⟨hl,hr⟩ := lr_mem hu
      rw [arc_stage_join,arc_stage_join,arc_adjust_rec]
      cases b
      · change hat u * (w []-s/2) +
          (√(1/2)*stage k ((arcTree m false).step (√2*s) (child false w)) (L u) +
          √(1/2)*stage k (child true w) (R u)) = _
        rw [ih k (by omega) false _ _ hl]
        simp only [Bool.false_eq_true,if_false]
        linear_combination s * arcAdjust m false (L u) * he
      · change hat u * (w []-s/2) +
          (√(1/2)*stage k (child false w) (L u) +
          √(1/2)*stage k ((arcTree m false).step (√2*s) (child true w)) (R u)) = _
        rw [ih k (by omega) false _ _ hr]
        simp only [if_true]
        linear_combination s * arcAdjust m false (R u) * he

theorem arc_bridge (m : ℕ) (b : Bool) (s : ℝ) :
    ∀ᵐ w ∂source, ∀ u ∈ unitTime,
      bridge ((arcTree m b).step s w) u = bridge w u + s * arcAdjust m b u := by
  filter_upwards [tame_full,(arcTree m b).full s tame_full] with w hw hw'
  intro u hu
  refine tendsto_nhds_unique (stage_limit hw' hu) (((stage_limit hw hu).add_const _).congr' ?_)
  filter_upwards [eventually_ge_atTop m] with k hk
  exact (arc_adjust_stage m k hk b s w hu).symm

end Roots
end MaxwellNetwork
