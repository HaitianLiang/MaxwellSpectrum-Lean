import FlowCompose
import SpinPlane
import TriangularNormal

/-! Exact coupling of all positive-time transitions on one Wiener and two Gaussian coordinates. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
open Pair.Rotating
namespace Sew
open scoped ENNReal
namespace Regularity
open Metric

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (A : Wiener μ)

def sampleLaw (μ : Measure Ω) := μ.prod pairLaw
instance [IsProbabilityMeasure μ] : IsProbabilityMeasure (sampleLaw μ) := by
  unfold sampleLaw; infer_instance

def gram (t : ℝ) (ω : Ω) := covariance (fun u => √t*A.W ω u)
def hor (t : ℝ) (w : Ω × Point) := tri (gram A t w.1) w.2
def speed (t a : ℝ) (w : Ω × Point) : Pose :=
  pose (spin a (hor A t w)) (A.W w.1 1)
def draw (t : ℝ) (z : Pose) (w : Ω × Point) := z + √t • speed A t z.2.2 w

theorem gram_meas (t : ℝ) : MeasSym (gram A t) := by
  have e : gram A t = fun z => covariance (theta t 0 (A.W z)) := by
    funext z; unfold gram theta; simp
  rw [e]
  exact theta_matrix t 0 A.joint

theorem speed_meas (t a : ℝ) : Measurable (speed A t a) := by
  have ha : Measurable (fun w : Ω × Point => (gram A t w.1).a) :=
    (gram_meas A t).a.comp measurable_fst
  have hb : Measurable (fun w : Ω × Point => (gram A t w.1).b) :=
    (gram_meas A t).b.comp measurable_fst
  have hd : Measurable (fun w : Ω × Point => (gram A t w.1).det) :=
    (gram_meas A t).det.comp measurable_fst
  have h : Measurable (fun w : Ω × Point => A.W w.1 1) :=
    A.joint.comp (measurable_fst.prodMk measurable_const)
  unfold speed spin hor tri pose
  fun_prop

theorem draw_meas (t : ℝ) (z : Pose) : Measurable (draw A t z) :=
  measurable_const.add (measurable_const.smul (speed_meas A _ _))

theorem gram_good {t : ℝ} (ht : 0 < t) : ∀ᵐ ω ∂μ, good (gram A t ω) := by
  filter_upwards [ae_all_iff.mpr (fun j : ℤ => halfW_avoid A (j*π/√t))] with ω h
  apply covariance_good (show Continuous (fun u => √t*A.W ω u) from continuous_const.mul (A.cont ω))
  intro hz
  obtain ⟨j,hj⟩ := Real.sin_eq_zero_iff.mp hz
  rw [A.start] at hj
  apply h j
  rw [eq_div_iff (sqrt_pos.mpr ht).ne']
  linarith only [hj]

def shiftXY (z y : Pose) : Pose := (y.1+z.1,y.2.1+z.2.1,y.2.2)

variable [IsProbabilityMeasure μ]

theorem sample_lintegral {t : ℝ} (ht : 0 < t) (z : Pose) {f : Pose → ℝ≥0∞}
    (hf : Measurable f) (hp : ∀ y, f (translate y) = f y) :
    (∫⁻ y, transition (pinned A) t z y * f y ∂base) =
      ∫⁻ w, f (draw A t z w) ∂sampleLaw μ := by
  let g := fun y => f (shiftXY z y)
  have hg : Measurable g := hf.comp (show Measurable (shiftXY z) by unfold shiftXY; fun_prop)
  have h : (∫⁻ y, transition (pinned A) t z y * f y ∂base) =
      ∫⁻ y, transition (pinned A) t (target z.2.2) y * g y ∂base := by
    rw [change_chart ((transition_meas _ _ _).mul hf),change_chart ((transition_meas _ _ _).mul hg)]
    apply lintegral_congr
    intro x
    rw [← lintegral_add_right_eq_self (fun q : Point =>
      transition (pinned A) t z (pose q x)*f (pose q x)) (z.1,z.2.1)]
    apply lintegral_congr
    intro q
    simp only [g,shiftXY,transition,target,pose,Prod.fst_add,Prod.snd_add,add_sub_cancel_right,sub_zero]
  rw [h,wiener_endpoint A ht _ hg (fun y => hp (shiftXY z y))]
  refine Eq.trans ?_ (lintegral_prod (μ := μ) (ν := pairLaw) (fun w => f (draw A t z w))
    (hf.comp (draw_meas A t z)).aemeasurable).symm
  apply lintegral_congr_ae
  filter_upwards [gram_good A ht] with ω hω
  let G := fun q => g (pose q (theta t z.2.2 (A.W ω) 1))
  have hG : Measurable G := hg.comp (show Measurable
    (fun q => pose q (theta t z.2.2 (A.W ω) 1)) by unfold pose; fun_prop)
  have hc : Continuous (fun u => √t*A.W ω u) := continuous_const.mul (A.cont ω)
  refine (spin_planar hc (2*t) z.2.2 hG).trans ?_
  refine (planar_tri ht hω (g := fun q => G (spin z.2.2 q))
    (hG.comp (spin_volume z.2.2).measurable)).trans ?_
  apply lintegral_congr
  intro w
  unfold G g
  congr 1
  ext <;> simp only [shiftXY,theta,pose,spin,draw,speed,hor,Prod.fst_add,
    Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

theorem sample_run {u : ℝ} (hu : 0 < u) (z : Pose) {f : Pose → ℝ} {M : ℝ}
    (hf : Measurable f) (hb : ∀ y, ‖f y‖ ≤ M) (hp : ∀ y, f (translate y) = f y) :
    run (pinned A) u f z = ∫ w, f (draw A (2*u) z w) ∂sampleLaw μ := by
  haveI := flow_probability (pinned A) hu.le z
  have hi := bounded_int (ν := flow (pinned A) z u) hf hb
  have hj : Integrable (fun w => f (draw A (2*u) z w)) (sampleLaw μ) :=
    bounded_int (hf.comp (draw_meas A (2*u) z)) (fun w => hb _)
  have h (g : Pose → ℝ≥0∞) (hg : Measurable g) (he : ∀ y, g (translate y) = g y) :
      (∫⁻ y, g y ∂flow (pinned A) z u) = ∫⁻ w, g (draw A (2*u) z w) ∂sampleLaw μ := by
    rw [flow,if_neg hu.ne',lintegral_withDensity_eq_lintegral_mul _ (transition_meas _ _ _) hg]
    exact sample_lintegral A (by positivity) z hg he
  rw [run,integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hj,h _ hf.ennreal_ofReal (by simp [hp]),
    h _ hf.neg.ennreal_ofReal (by simp [hp])]

end Regularity
end Sew
end Lift
end Vision
end BridgeSpectrum
