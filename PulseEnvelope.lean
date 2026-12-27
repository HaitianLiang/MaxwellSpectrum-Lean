import PulseBlock

/-! A joint envelope after marking the full Gaussian spatial density. The proof only uses one-dimensional marginals of the angular drivers. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


def pulseSum (hn : 3 ≤ n) (t : ℝ) (y d : Coord n) (w : Drivers n) (q : Space n) :=
  ∑ i, pulseMark n t (pinnedBlocks hn t y d w i) (q i)

def pulseMajor (hn : 3 ≤ n) (t : ℝ) (y d : Coord n) (w : Drivers n) :=
  ∑ i, ENNReal.ofReal (exp (pulseBeta * speed n t * (pinnedBlocks hn t y d w i).det⁻¹))

theorem pulseMajor_meas (hn : 3 ≤ n) (t : ℝ) (y d : Coord n) :
    Measurable (pulseMajor hn t y d) :=
  Finset.measurable_sum _ fun i _ => (measurable_const.mul
    (matrix_measurable (pinned (angularDriver hn i)) _ _ (measurable_const (a := 2*π*d i))
      measurable_id).det.inv).exp.ennreal_ofReal

theorem pulseConst_pos : 0 < pulseConst :=
  add_pos_of_pos_of_nonneg (exp_pos _) (tsum_nonneg fun k => pow_nonneg pulseGeom_range.1.le k)

theorem pulseMajor_int (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t) (hs : speed n t ≤ 1) (y d : Coord n) :
    (∫⁻ w, pulseMajor hn t y d w ∂batch n) ≤ ENNReal.ofReal (n*pulseConst) := by
  have hm (i : Fin n) : Measurable (fun w => ENNReal.ofReal
      (exp (pulseBeta * speed n t * (pinnedBlocks hn t y d w i).det⁻¹))) :=
    (measurable_const.mul (matrix_measurable (pinned (angularDriver hn i)) _ _
      (measurable_const (a := 2*π*d i)) measurable_id).det.inv).exp.ennreal_ofReal
  unfold pulseMajor
  rw [lintegral_finset_sum _ fun i _ => hm i]
  refine (sum_le_sum (s := Finset.univ) (fun i _ =>
    pulse_moment (pinned (angularDriver hn i)) (pinned_law _) (speed_pos hn ht) hs
      (2*π*y i) (2*π*d i))).trans ?_
  simp [ENNReal.ofReal_mul]

def pulsePrice (n : ℕ) (t : ℝ) := (2/(pulseSlope n*t))^n

theorem pulse_envelope (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t) (y d : Coord n)
    (w : Drivers n) (hw : ∀ i, good (pinnedBlocks hn t y d w i)) (q : Space n) :
    ENNReal.ofReal (exp (pulseSum hn t y d w q)) * pinWeight hn t y d w q ≤
      prefloor n t * ENNReal.ofReal (pulsePrice n t) * pulseMajor hn t y d w := by
  have hp := pulseSlope_pos hn
  have h := prod_le_prod' (s := Finset.univ) (fun i _ =>
    pulse_atom hn ht (hw i) (block_trace hn t y d w i) (q i))
  rw [prod_mul_distrib,prod_mul_distrib,prod_mul_distrib,prod_const,prod_const,
    card_univ,Fintype.card_fin,← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (exp_pos _).le),
    ← Real.exp_sum] at h
  let v := fun i => pulseAtom n t (pinnedBlocks hn t y d w i)
  have hh : ∏ i, v i ≤ pulseMajor hn t y d w :=
    (max_control hn v).trans (le_of_eq (sum_congr rfl fun i _ => pulseAtom_power hn ht _))
  let A := ENNReal.ofReal (pulseSlope n*t)^n
  have ha : 0 < A := pos_iff_ne_zero.mpr (pow_ne_zero _ (ENNReal.ofReal_pos.mpr (by positivity)).ne')
  refine drift_cancel_le ha (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
    (h.trans ((mul_le_mul_left' hh _).trans (le_of_eq ?_)))
  have he : peak (2*t)^n = A * (prefloor n t * ENNReal.ofReal (pulsePrice n t)) := by
    unfold A prefloor pulsePrice commonPeak peak
    rw [ENNReal.ofReal_pow (by positivity),← mul_pow,← mul_pow,← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    field_simp
    ring
  rw [he,mul_assoc]

end Roots
end MaxwellNetwork
