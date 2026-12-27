import DiffTensor
import DiffIntegral
import SpinPlane

/-! Lift the common integral to each coordinate, rotating into the initial horizontal frame. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


open Pair.Rotating Regularity

def speed (n : ℕ) (t : ℝ) := (2*π*√t*deviation n)^2

theorem speed_pos (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t) : 0 < speed n t := by
  have h := deviation_pos hn
  unfold speed
  positivity

def phase (t a : ℝ) (w : Drivers n) (i : Fin n) (s : ℝ) :=
  2*π*(a + √t * noise w s i)

theorem phase_path (hn : 3 ≤ n) (t a : ℝ) (w : Drivers n) (i : Fin n) (s : ℝ) :
    2*π*a + theta (speed n t) 0 ((angularDriver hn i).W w) s = phase t a w i s := by
  have hp := deviation_pos hn
  unfold theta speed phase
  rw [Real.sqrt_sq (by positivity : 0 ≤ 2*π*√t*deviation n),← angular_scale hn]
  ring

theorem common_matrix {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (A : Wiener μ) (ω : Ω) (τ : ℝ) :
    covariance (theta τ 0 (common.W (track A ω))) = covariance (theta τ 0 (A.W ω)) := by
  have h : common.W (track A ω) = readAt (track A ω) := by
    funext s
    change readZero _ _ = _
    rw [readZero,read_track _ _ (show (0:ℝ) ∈ unitTime from ⟨le_rfl,zero_le_one⟩),A.start,sub_zero]
  rw [h,read_matrix]

def displacement (hn : 3 ≤ n) (t a : ℝ) (w : Drivers n) (i : Fin n) (x : Sample) : Point :=
  spin (2*π*a) (integralPair t (speed n t) (track (angularDriver hn i) w,track standard x))

theorem displacement_meas (hn : 3 ≤ n) (t a : ℝ) (w : Drivers n) (i : Fin n) :
    Measurable (displacement hn t a w i) :=
  (spin_volume _).measurable.comp ((integralPair_meas _ _).comp
    (measurable_const.prodMk (track_meas standard)))

theorem block_law (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t) (i : Fin n) :
    ∀ᵐ w ∂batch n, ∀ a, probability.map (displacement hn t a w i) =
      planar (2*t) (covariance (phase t a w i)) := by
  let A := angularDriver hn i
  have h := integralPair_law ht (speed_pos hn ht)
  rw [show ae tracks = ae ((batch n).map (track A)) from
    congrArg ae (wiener_unique standard A)] at h
  filter_upwards [ae_of_ae_map (track_meas A).aemeasurable h] with w hw
  intro a
  rw [← show (fun s => 2*π*a + theta (speed n t) 0 (A.W w) s) = phase t a w i from
    funext (phase_path hn t a w i)]
  have hc : Continuous (theta (speed n t) 0 (A.W w)) :=
    continuous_const.add (continuous_const.mul (A.cont _))
  apply Measure.ext_of_lintegral
  intro f hf
  have hm : Measurable (fun x => integralPair t (speed n t) (track A w,x)) :=
    (integralPair_meas _ _).comp (measurable_const.prodMk measurable_id)
  rw [common_matrix] at hw
  rw [lintegral_map hf (displacement_meas _ _ _ _ _),spin_planar hc _ _ hf,
    ← hw]
  have hf' : Measurable (fun q => f (spin (2*π*a) q)) := hf.comp (spin_volume _).measurable
  rw [lintegral_map hf' hm]
  exact (lintegral_map (hf'.comp hm) (track_meas standard)).symm

end Roots
end MaxwellNetwork
