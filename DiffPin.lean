import DiffSplit
import InverseMoments

/-! Replacing all angular endpoints without changing the joint law of their correlated bridge fluctuations. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


open Pair.Rotating

def forgetEnd (w : Drivers n) : Forest n := fun i => (w i).2

theorem forget_preserves : MeasurePreserving (forgetEnd (n := n)) (batch n) (forestLaw n) := by
  have h : probability.map Prod.snd = source := by
    rw [probability,Measure.map_snd_prod,measure_univ,one_smul]
  refine ⟨measurable_pi_lambda _ fun i => (measurable_pi_apply i).snd,?_⟩
  have e := product_law (n := n) (fun _ => Prod.snd) (fun _ => measurable_snd)
  simp only [h] at e
  exact e

def replaceEnd (z : Coord n × Drivers n) : Drivers n := pack (z.1,forgetEnd z.2)

theorem replace_preserves : MeasurePreserving (replaceEnd (n := n))
    ((vectorLaw n).prod (batch n)) (batch n) :=
  pack_preserves.comp ((MeasurePreserving.id _).prod forget_preserves)

theorem scaled_fluct (hn : 3 ≤ n) (w : Drivers n) (s : ℝ) (i : Fin n) :
    deviation n * fluctuation (angularDriver hn i) w s = fluct (forgetEnd w) s i := by
  let e : Coord n := fun i => (w i).1
  have h (s : ℝ) : noise w s i = fluct (forgetEnd w) s i + s * center e i :=
    noise_pack e (forgetEnd w) s i
  have he : noise w 1 i = center e i := by
    rw [h]
    simp [fluct,center,pinnedPath.pin1]
  rw [fluctuation,mul_sub,mul_left_comm (deviation n) s,angular_scale,angular_scale,he,h]
  ring

def pinnedBlocks (hn : 3 ≤ n) (t : ℝ) (y d : Coord n) (w : Drivers n) (i : Fin n) :=
  matrix (speed n t) (2*π*y i) (2*π*d i) (fluctuation (angularDriver hn i) w)

theorem pinned_phase_eq (hn : 3 ≤ n) (t : ℝ) (y d : Coord n) (w : Drivers n) (i : Fin n) :
    covariance (pinnedPhase t y d (forgetEnd w) i) = pinnedBlocks hn t y d w i := by
  unfold pinnedBlocks matrix
  apply congrArg covariance
  funext s
  have hp := deviation_pos hn
  rw [pinnedPhase,Sew.angle,speed,Real.sqrt_sq (by positivity : 0 ≤ 2*π*√t*deviation n),
    ← scaled_fluct hn]
  ring

theorem cloud_replaced (hn : 3 ≤ n) (t : ℝ) (y e : Coord n) (w : Drivers n) :
    gaussianCloud t y (replaceEnd (e,w)) =
      Measure.pi (fun i => planar (2*t) (pinnedBlocks hn t y (offset t e) w i)) := by
  unfold gaussianCloud replaceEnd
  simp only [phase_pack,pinned_phase_eq hn]

theorem pinned_good (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t) (y d : Coord n) :
    ∀ᵐ w ∂batch n, ∀ i, good (pinnedBlocks hn t y d w i) :=
  ae_all_iff.mpr fun i => matrix_good (pinned (angularDriver hn i))
    (speed_pos hn ht) (2*π*y i) (2*π*d i)

end Roots
end MaxwellNetwork
