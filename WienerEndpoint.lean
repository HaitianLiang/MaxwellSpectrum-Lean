import TrackLaw
import EndpointLaw

/-! The endpoint formula for an arbitrary continuous Wiener process, as a Borel path integral. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
open Pair.Rotating

namespace Sew
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (A : Wiener μ)

def readAt (w : Track) (s : ℝ) := w (Set.projIcc 0 1 zero_le_one s)

theorem read_meas : Measurable (Function.uncurry readAt) := by
  have h : Continuous (fun z : Track × ℝ => (z.1,Set.projIcc 0 1 zero_le_one z.2)) :=
    continuous_fst.prodMk (continuous_projIcc.comp continuous_snd)
  exact (continuous_eval.comp h).measurable

theorem read_track (ω : Ω) {s : ℝ} (hs : s ∈ unitTime) :
    readAt (track A ω) s = A.W ω s := by
  rw [readAt,Set.projIcc_of_mem _ hs]; rfl

theorem read_matrix (t a : ℝ) (ω : Ω) :
    covariance (theta t a (readAt (track A ω))) = covariance (theta t a (A.W ω)) := by
  have h (g : ℝ → ℝ) :
      (∫ u in unitTime, g (theta t a (readAt (track A ω)) u)) =
        ∫ u in unitTime, g (theta t a (A.W ω) u) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro s hs
    change g (a + √t*readAt (track A ω) s) = _
    rw [read_track A ω hs]; rfl
  unfold covariance
  rw [h (fun x => cos x^2),h (fun x => sin x*cos x),h (fun x => sin x^2)]

theorem theta_matrix {Z : Type*} [MeasurableSpace Z] (t a : ℝ) {w : Z → ℝ → ℝ}
    (hw : Measurable (Function.uncurry w)) :
    MeasSym (fun z => covariance (theta t a (w z))) := by
  have hp : Measurable (fun z : Z × ℝ => theta t a (w z.1) z.2) :=
    measurable_const.add (measurable_const.mul hw)
  have h (g : ℝ → ℝ) (hg : Measurable g) :
      Measurable (fun z => ∫ u in unitTime, g (theta t a (w z) u)) :=
    (hg.comp hp).stronglyMeasurable.integral_prod_right'.measurable
  exact ⟨h (fun x => cos x^2) (by fun_prop),h (fun x => sin x*cos x) (by fun_prop),
    h (fun x => sin x^2) (by fun_prop)⟩

def observation (t a : ℝ) (f : Pose → ℝ≥0∞) (w : Track) :=
  ∫⁻ q, f (pose q (theta t a (readAt w) 1))
    ∂planar (2*t) (covariance (theta t a (readAt w)))

theorem observation_meas (t a : ℝ) {f : Pose → ℝ≥0∞} (hf : Measurable f) :
    Measurable (observation t a f) := by
  have hm : MeasSym (fun z : Track × Point => covariance (theta t a (readAt z.1))) :=
    theta_matrix t a (w := fun z : Track × Point => readAt z.1)
      (read_meas.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  have h : Measurable (fun z : Track × Point => theta t a (readAt z.1) 1) :=
    measurable_const.add (measurable_const.mul
      (read_meas.comp (measurable_fst.prodMk measurable_const)))
  have hq : Measurable (fun z : Track × Point => f (pose z.2 (theta t a (readAt z.1) 1))) :=
    hf.comp ((measurable_fst.comp measurable_snd).prodMk
      ((measurable_snd.comp measurable_snd).prodMk h))
  unfold observation
  have htest (u : ℝ) : Measurable (fun q => f (pose q u)) :=
    hf.comp (by unfold pose; fun_prop)
  simp_rw [planar_test _ _ (htest _)]
  exact ((hm.spatialM (2*t) measurable_snd).mul hq).lintegral_prod_right'

theorem observation_track (t a : ℝ) (f : Pose → ℝ≥0∞) (ω : Ω) :
    observation t a f (track A ω) =
      ∫⁻ q, f (pose q (theta t a (A.W ω) 1)) ∂planar (2*t) (covariance (theta t a (A.W ω))) := by
  have he : theta t a (readAt (track A ω)) 1 = theta t a (A.W ω) 1 := by
    rw [theta,theta,read_track A ω (by constructor <;> norm_num)]
  simp only [observation,he,read_matrix]

theorem wiener_endpoint [IsProbabilityMeasure μ] {t : ℝ} (ht : 0 < t) (a : ℝ)
    {f : Pose → ℝ≥0∞} (hf : Measurable f) (hp : ∀ z, f (translate z) = f z) :
    (∫⁻ z, transition (pinned A) t (target a) z * f z ∂base) =
    ∫⁻ ω, ∫⁻ q, f (pose q (theta t a (A.W ω) 1))
      ∂planar (2*t) (covariance (theta t a (A.W ω))) ∂μ := by
  have h := congrArg (fun m => ∫⁻ w, observation t a f w ∂m) (restore_law A)
  simp only [lintegral_map (observation_meas t a hf) (track_meas _),observation_track] at h
  exact (endpoint_integral (pinned A) ht a hf hp).trans h


open ProbabilityTheory
open scoped NNReal

theorem halfW_avoid (v : ℝ) : ∀ᵐ ω ∂μ, A.W ω (1/2) ≠ v := by
  obtain ⟨w,hw,he⟩ := A.finite 1 (fun _ => 1/2) (fun _ => 1)
    (by intro i; constructor <;> norm_num) 0
  norm_num [linearObs] at he
  norm_num [brownVar] at hw
  have hn : w ≠ 0 := by
    intro hz
    rw [hz] at hw
    norm_num at hw
  have hm : Measurable (fun ω => A.W ω (1/2)) :=
    A.joint.comp (measurable_id.prodMk measurable_const)
  have hh : μ.map (fun ω => A.W ω (1/2)) {v} = 0 := by
    rw [he]
    exact gaussianReal_absolutelyContinuous 0 hn (measure_singleton v)
  rw [Measure.map_apply hm (measurableSet_singleton _)] at hh
  exact ae_iff.mpr (by simpa [preimage] using hh)

theorem conditional_plane {t : ℝ} (ht : 0 < t) (a : ℝ) :
    ∀ᵐ ω ∂μ, let φ := theta t a (A.W ω)
      let P := planar (2*t) (covariance φ)
      IsProbabilityMeasure P ∧
      ∀ u v : ℝ, (∫⁻ q, ENNReal.ofReal (exp (u*q.1+v*q.2)) ∂P) =
        ENNReal.ofReal (exp (t/2*(∫ s in unitTime, sample φ u v s))) := by
  filter_upwards [ae_all_iff.mpr (fun j : ℤ => halfW_avoid A (j*π/√t))] with ω h
  have hc : Continuous (theta t a (A.W ω)) := continuous_const.add (continuous_const.mul (A.cont ω))
  have hg : good (covariance (theta t a (A.W ω))) := by
    apply covariance_good hc
    intro hz
    obtain ⟨j,hj⟩ := Real.sin_eq_zero_iff.mp hz
    unfold theta at hj
    rw [A.start] at hj
    apply h j
    rw [eq_div_iff (sqrt_pos.mpr ht).ne']
    linarith only [hj]
  refine ⟨planar_prob (by positivity) hg,?_⟩
  intro u v
  rw [planar_mgf (by positivity) hg,integrate_quad hc,show 2*t/4=t/2 by ring]

end Sew

end Lift
end Vision
end BridgeSpectrum

