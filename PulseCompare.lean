import PulseWindow

/-! Local comparison of two correlated Gaussian mixtures, for arbitrary angular displacements. Every spatial plane is controlled on the same posterior event. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


def pulseLoss (n : ℕ) := ENNReal.ofReal (2*exp 1)^n

theorem pulse_angles {t u : ℝ} {y d y' d' : Coord n} (_hu : 0 < u)
    (hy : ‖y-y'‖ ≤ u/16) (hd : ‖d-d'‖ ≤ u/16) (i : Fin n)
    (g : ℝ → ℝ) {s : ℝ} (hs : s ∈ unitTime) :
    |Sew.angle t (2*π*y i) (2*π*d i) g s - Sew.angle t (2*π*y' i) (2*π*d' i) g s| ≤ u := by
  have ha : |y i-y' i| ≤ u/16 := by simpa using (norm_le_pi_norm (y-y') i).trans hy
  have hb : |d i-d' i| ≤ u/16 := by simpa using (norm_le_pi_norm (d-d') i).trans hd
  unfold Sew.angle
  rw [add_sub_add_right_eq_sub,add_sub_add_comm,← mul_sub,← sub_mul,← mul_sub]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul _ s,abs_mul (2*π),abs_of_pos (by positivity : 0 < 2*π),abs_of_nonneg hs.1]
  have hx : 2*π ≤ 8 := by linarith [pi_lt_four]
  have h := mul_le_of_le_one_right (show 0 ≤ 2*π*|d i-d' i| by positivity) hs.2
  linarith [mul_le_mul hx ha (abs_nonneg _) (by norm_num),mul_le_mul hx hb (abs_nonneg _) (by norm_num)]

theorem pulse_blocks (hn : 3 ≤ n) {t R K u : ℝ} (H : PulseWindow n t R K u)
    {y d y' d' : Coord n} (hy : ‖y-y'‖ ≤ u/16) (hd : ‖d-d'‖ ≤ u/16)
    {q p : Space n} (hq : ‖q‖ ≤ R) (hp : ‖p‖ ≤ R) (he : ‖q-p‖ ≤ u)
    {w : Drivers n} (h₁ : ∀ i, good (pinnedBlocks hn t y d w i))
    (h₂ : ∀ i, good (pinnedBlocks hn t y' d' w i)) (hs : pulseSum hn t y d w q ≤ K) :
    pinWeight hn t y d w q ≤ pulseLoss n * pinWeight hn t y' d' w p := by
  have h (i : Fin n) :
      Sew.spatial (2*t) (pinnedBlocks hn t y d w i) (q i).1 (q i).2 ≤
        ENNReal.ofReal (2*exp 1) * Sew.spatial (2*t) (pinnedBlocks hn t y' d' w i) (p i).1 (p i).2 := by
    let B := pinned (angularDriver hn i)
    have hφ := leg_continuous B (speed n t) (2*π*y i) (2*π*d i) w
    have hψ := leg_continuous B (speed n t) (2*π*y' i) (2*π*d' i) w
    have ha := fun s hs => pulse_angles (t := speed n t) H.width hy hd i (B.path w) (s := s) hs
    have hv : ‖p i-q i‖ ≤ u := by
      rw [norm_sub_rev]
      exact (norm_le_pi_norm (q-p) i).trans he
    have hm : pulseMark n t (pinnedBlocks hn t y d w i) (q i) ≤ K :=
      (single_le_sum (f := fun j => pulseMark n t (pinnedBlocks hn t y d w j) (q j))
        (fun j _ => pulseMark_nn hn H.time (h₁ j) (block_trace hn t y d w j) _)
        (Finset.mem_univ i)).trans hs
    have hx := pulse_transfer hn H (h₁ i) (h₂ i) (block_trace hn t y d w i) hm
      (pulse_det hψ hφ (fun s h => by rw [abs_sub_comm]; exact ha s h))
      (pulse_adjugate H.time H.radius H.width.le ((norm_le_pi_norm p i).trans hp)
        ((norm_le_pi_norm q i).trans hq) hv hψ hφ
        (fun s h => by rw [abs_sub_comm]; exact ha s h) (h₂ i) (h₁ i))
    exact pulse_ratio H.time (h₁ i) (h₂ i) hx.1 hx.2
  have hh := prod_le_prod' (s := Finset.univ) fun i _ => h i
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] at hh
  exact hh

end Roots
end MaxwellNetwork
