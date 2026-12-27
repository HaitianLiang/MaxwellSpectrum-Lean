import ArcSpend

/-! Realize the angular perturbation on either side of the midpoint in the original pinned phase. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


def arcStart (b : Bool) (y : Coord n) : Coord n := if b then 0 else y
def arcJump (b : Bool) (e y : Coord n) : Coord n := if b then y else e-y

def arcPath (t : ℝ) (b : Bool) (e y : Coord n) (w : Drivers n) :=
  pinnedPhase t (arcStart b y) (arcJump b e y) (forgetEnd w)

theorem arc_path_shift {t : ℝ} (ht : 0 < t) (b : Bool) (e y : Coord n) (i j : Fin n) (m : ℕ)
    (s : ℝ) (w w' : Drivers n) {u : ℝ}
    (h : fluct (forgetEnd w') u j = fluct (forgetEnd w) u j +
      (s/√t * arcAdjust m b u) * ray i j) :
    arcPath t b e (y+s • ray i) w' j u = arcPath t b e y w j u + arcPhase m b i j s u := by
  have hh : √t*(s/√t) = s := mul_div_cancel₀ _ (by positivity)
  cases b <;> simp only [arcPath,pinnedPhase,h,arcStart,arcJump,arcPhase,Bool.false_eq_true,
    if_true,if_false,Pi.add_apply,Pi.sub_apply,Pi.zero_apply,Pi.smul_apply,smul_eq_mul,mul_add (√t),
    ← mul_assoc (√t),hh,arcAdjust,arcDist] <;> ring

theorem arc_paths {t : ℝ} (ht : 0 < t) (b : Bool) (e y : Coord n) (i : Fin n) (m : ℕ) (s : ℝ) :
    ∃ A : ArcMove (batch n), A.fee = 2^m-1 ∧
    ∀ᵐ w ∂batch n, ∀ j, ArcChange (arcPath t b e y w j)
      (arcPath t b e (y+s • ray i) (A.step (s/√t) w) j)
      (arcPath t b e (y+(-s) • ray i) (A.step (-(s/√t)) w) j) (arcPhase m b i j s) := by
  obtain ⟨A,ha,h⟩ := arc_fluct m b i
  refine ⟨A,ha,?_⟩
  rw [← neg_div]
  filter_upwards [h (s/√t),h (-s/√t)] with w hp hn'
  intro j u hu
  refine ⟨arc_path_shift ht b e y i j m s _ _ (hp u hu j),?_⟩
  rw [arc_path_shift ht b e y i j m (-s) _ _ (hn' u hu j),arcPhase,arcPhase]; ring

def arcMatrix (hn : 3 ≤ n) (t : ℝ) (b : Bool) (e y : Coord n) :=
  pinnedBlocks hn t (arcStart b y) (arcJump b e y)

def arcAtom (hn : 3 ≤ n) (t : ℝ) (b : Bool) (e : Coord n) (x : Cover n) (w : Drivers n)
    (j : Fin n) := Sew.spatial (2*t) (arcMatrix hn t b e x.1 w j) (x.2 j).1 (x.2 j).2

def arcTotal (hn : 3 ≤ n) (t : ℝ) (b : Bool) (e : Coord n) (x : Cover n) (w : Drivers n) :=
  pulseSum hn t (arcStart b x.1) (arcJump b e x.1) w x.2

theorem arc_component (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t) (hu : t ≤ 1)
    (b : Bool) (e : Coord n) (x : Cover n) (w : Drivers n)
    (hw : ∀ j, good (arcMatrix hn t b e x.1 w j)) (s : ℝ) (j : Fin n) :
    let D := (arcMatrix hn t b e x.1 w j).det
    let L := pulseAction t (arcMatrix hn t b e x.1 w j) (x.2 j)
    let K := arcBill n t s (pulseSize x.2) (arcTotal hn t b e x w)
    32*(arcRate*s^2*(1/pulseSize x.2))*(1+L) ≤ K*D ∧ s^2 ≤ K*t*D := by
  apply arc_bill hn ht hu (pulseSize_ge hn _) (hw j).2.2
    (pulseAction_nn ht (hw j) (block_trace hn t _ _ w j) (x.2 j))
  exact single_le_sum (f := fun k => pulseMark n t (arcMatrix hn t b e x.1 w k) (x.2 k))
    (fun k _ => pulseMark_nn hn ht (hw k) (block_trace hn t _ _ w k) _) (Finset.mem_univ j)

end Roots
end MaxwellNetwork
