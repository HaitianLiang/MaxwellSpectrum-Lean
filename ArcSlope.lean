import ArcFlow

/-! Convergence and mean-value bound of symmetric difference quotients. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


def arcDiff (hn : 3 ≤ n) (u : Dir n) (f : Full n → ℝ) (s : ℝ) (z : Full n) :=
  (f (arcFlow hn s u z)-f (arcFlow hn (-s) u z))/(2*s)

theorem arc_diff_limit (hn : 3 ≤ n) {f : Full n → ℝ} (hf : testClass f) (u : Dir n) :
    ArcLimit (arcDiff hn u f) (arcD hn u f) := by
  have h := arc_translated hn hf u
  refine ⟨fun s => ((h.meas s).sub (h.meas (-s))).div_const _,?_,?_⟩
  · obtain ⟨C,hC⟩ := entry_bound hn hf (some u)
    refine ⟨max 0 C,fun s _ z => ?_⟩
    by_cases hs : s = 0
    · simp [arcDiff,hs]
    have hd (r : ℝ) : ‖arcD hn u f (arcFlow hn r u z.val)‖ ≤ C := hC ⟨_,arc_state hn u r z⟩
    have hh := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r _ => (arc_flow_deriv hn hf u z.val r).hasDerivWithinAt)
      (fun r _ => hd r) (Set.mem_univ (-s)) (Set.mem_univ s)
    rw [sub_neg_eq_add,← two_mul] at hh
    rw [arcDiff,norm_div,div_le_iff₀ (norm_pos_iff.mpr (by positivity))]
    exact hh.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  intro z
  let A (s : ℝ) := f (arcFlow hn s u z)
  have hd : HasDerivAt A (arcD hn u f z) 0 := by
    simpa only [arc_flow_zero] using arc_flow_deriv hn hf u z 0
  have he : HasDerivAt (fun s => (A s-A (-s))/2) (arcD hn u f z) 0 := by
    have hh := (hd.sub (hd.comp_of_eq 0 (hasDerivAt_id' (0:ℝ)).neg (by simp))).div_const 2
    simpa only [Function.comp_def,show (arcD hn u f z-arcD hn u f z * -1)/2 = arcD hn u f z by ring]
      using hh
  refine (hasDerivAt_iff_tendsto_slope.mp he).congr' (Eventually.of_forall fun s => ?_)
  rw [slope_def_field]
  simp only [neg_zero,sub_self,zero_div,sub_zero,div_div_eq_mul_div,arcDiff,A]
  ring

def arcPlus (hn : 3 ≤ n) (u : Dir n) (f g : Full n → ℝ) (s : ℝ) (z : Full n) :=
  f (arcFlow hn s u z) + s*g (arcFlow hn s u z)

theorem arc_plus_test (hn : 3 ≤ n) {f g : Full n → ℝ} (hf : testClass f) (hg : testClass g)
    (u : Dir n) (s : ℝ) : testClass (arcPlus hn u f g s) :=
  arc_add_test (arc_flow_test hn hf s u) (arc_const_test _ (arc_flow_test hn hg s u))

theorem arc_plus_limit (hn : 3 ≤ n) {f g : Full n → ℝ} (hf : testClass f) (hg : testClass g)
    (u : Dir n) : ArcLimit (fun s z => pulseSize z.2*arcPlus hn u f g s z*arcPlus hn u f g s z)
      (fun z => pulseSize z.2*f z*f z) := by
  have h := (arc_weighted hn hf u).add (arc_weighted hn hg u).scale
  have h' := (arc_translated hn hf u).add (arc_translated hn hg u).scale
  simp only [add_zero] at h h'
  have he : (fun s (z : Full n) => pulseSize z.2*arcPlus hn u f g s z) = fun s z =>
      pulseSize z.2*f (arcFlow hn s u z)+s*(pulseSize z.2*g (arcFlow hn s u z)) := by
    ext; unfold arcPlus; ring
  rw [← he] at h
  exact h.mul h'

end Roots
end MaxwellNetwork
