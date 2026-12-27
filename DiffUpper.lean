import DiffBounds

/-! A pointwise finite bound on the pinned spatial profile, uniform in both angular arguments and spatial displacement. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


open Pair.Rotating

def controlWeight (hn : 3 ≤ n) (t : ℝ) (y d : Coord n) (w : Drivers n) (i : Fin n) :=
  ENNReal.ofReal (inverseD (pinned (angularDriver hn i)) (speed n t) (2*π*y i) (2*π*d i) n w)

theorem weight_bound (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t) (y d : Coord n) (w : Drivers n)
    (hw : ∀ i, good (pinnedBlocks hn t y d w i)) (q : Space n) :
    pinWeight hn t y d w q ≤ peak (2*t)^n * ∑ i, controlWeight hn t y d w i := by
  let v := fun i => ENNReal.ofReal ((pinnedBlocks hn t y d w i).det⁻¹)
  have h : pinWeight hn t y d w q ≤ ∏ i, peak (2*t)*v i :=
    prod_le_prod' fun i _ => spatial_bound (by positivity) (hw i) (block_trace hn t y d w i) (q i)
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] at h
  refine h.trans (mul_le_mul_left' ((max_control hn v).trans ?_) _)
  refine sum_le_sum fun i _ => le_of_eq ?_
  unfold v
  rw [← ENNReal.ofReal_pow (inv_nonneg.mpr (hw i).2.2.le)]
  rfl

def ceiling (n : ℕ) (t : ℝ) :=
  peak (2*t)^n * ∑ _i : Fin n, ENNReal.ofReal (inverseBound (speed n t) n)

theorem ceiling_finite (n : ℕ) (t : ℝ) : ceiling n t < ⊤ := by
  unfold ceiling peak
  exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
    (ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.ofReal_lt_top)

theorem profile_bound (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t) (y d : Coord n) (q : Space n) :
    profile hn t y d q ≤ ceiling n t := by
  have hm (i : Fin n) : Measurable (fun w => controlWeight hn t y d w i) :=
    (inverse_meas (pinned (angularDriver hn i)) _ _ _ n).ennreal_ofReal
  have h : profile hn t y d q ≤ ∫⁻ w, peak (2*t)^n * ∑ i, controlWeight hn t y d w i ∂batch n :=
    lintegral_mono_ae ((pinned_good hn ht y d).mono fun w hw => weight_bound hn ht y d w hw q)
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun i _ => hm i),
    lintegral_finset_sum _ (fun i _ => hm i)] at h
  refine h.trans (mul_le_mul_left' (sum_le_sum fun i _ => ?_) _)
  exact inverse_estimate (pinned (angularDriver hn i)) (pinned_law _)
    (speed_pos hn ht) (2*π*y i) (2*π*d i) n

theorem profile_range (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t) (y d : Coord n) (q : Space n) :
    0 < profile hn t y d q ∧ profile hn t y d q < ⊤ :=
  ⟨profile_pos hn ht y d q,(profile_bound hn ht y d q).trans_lt (ceiling_finite n t)⟩

end Roots
end MaxwellNetwork
