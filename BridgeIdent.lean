import JointSew
import WienerEndpoint

/-! Identification of the whole continuous pinned process after sewing, not only its one-time laws. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
open Pair.Rotating

namespace Sew
open scoped ENNReal

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} (B : PinnedGaussian μ) (C : PinnedGaussian ν)

def pathTrack (ω : Ω) : Track := ⟨fun u => B.path ω u, (B.cont ω).comp continuous_subtype_val⟩

theorem pathTrack_meas : Measurable (pathTrack B) := by
  obtain ⟨s,hs,hd⟩ := TopologicalSpace.exists_countable_dense (↥unitTime)
  haveI := hs.to_subtype
  let r := fun w : Track => fun u : s => w u.1
  have hc : Continuous r := continuous_pi fun u => (ContinuousMap.evalCLM ℝ u.1).continuous
  have hi : Function.Injective r := by
    intro w v he
    have h : s ⊆ {x | w x = v x} := fun x hx => congrFun he (⟨x,hx⟩ : s)
    have hs' := closure_minimal h (isClosed_eq w.continuous v.continuous)
    exact ContinuousMap.ext fun x => hs' (hd x)
  apply (hc.measurableEmbedding hi).measurable_comp_iff.mp
  exact measurable_pi_lambda _ fun u => B.noise.at_time (u.1:ℝ)

theorem bridge_unique [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hB : BridgeLaw B) (hC : BridgeLaw C) :
    μ.map (pathTrack B) = ν.map (pathTrack C) := by
  refine MeasureTheory.ext_of_integral_char_eq (V := Track) (W := ↥obsSpace) (e := Real.probChar)
    (L := pairing) Real.continuous_probChar Real.probChar_ne_one separate pairing_cont ?_
  intro F
  have hs : (μ.map (pathTrack B)).map F.val = (ν.map (pathTrack C)).map F.val := by
    obtain ⟨n,u,c,hu⟩ := finite_obs F
    obtain ⟨v,hv,ha⟩ := hB n (fun i => u i) c (fun i => (u i).property)
    obtain ⟨v',hv',hd⟩ := hC n (fun i => u i) c (fun i => (u i).property)
    have hvv : v = v' := by ext; exact hv.trans hv'.symm
    rw [hvv] at ha
    rw [Measure.map_map F.val.continuous.measurable (pathTrack_meas B),
      Measure.map_map F.val.continuous.measurable (pathTrack_meas C)]
    change μ.map (fun ω => F.val (pathTrack B ω)) = ν.map (fun ω => F.val (pathTrack C ω))
    simp_rw [hu]
    exact ha.trans hd.symm
  let e := fun x : ℝ => (probChar x : ℂ)
  have he : Continuous e := continuous_subtype_val.comp continuous_probChar
  change (∫ w, e (F.val w) ∂μ.map (pathTrack B)) = ∫ w, e (F.val w) ∂ν.map (pathTrack C)
  rw [← integral_map F.val.continuous.measurable.aemeasurable he.aestronglyMeasurable,
    ← integral_map F.val.continuous.measurable.aemeasurable he.aestronglyMeasurable,hs]

variable [IsProbabilityMeasure μ]
theorem sewn_identical (hB : BridgeLaw B) :
    (space μ).map (pathTrack (joined B)) = μ.map (pathTrack B) :=
  bridge_unique (joined B) B (joined_law B hB) hB

def trackPlane (T a l : ℝ) (q : Point) (w : Track) :=
  spatial T (matrix (T/2) a l (readAt w)) q.1 q.2

theorem trackPlane_meas (T a l : ℝ) (q : Point) : Measurable (trackPlane T a l q) := by
  have hp : Measurable (fun z : Track × ℝ => angle (T/2) a l (readAt z.1) z.2) :=
    (measurable_const.add (measurable_const.mul measurable_snd)).add
      (measurable_const.mul read_meas)
  have h (g : ℝ → ℝ) (hg : Measurable g) :
      Measurable (fun z => ∫ u in unitTime, g (angle (T/2) a l (readAt z) u)) :=
    (hg.comp hp).stronglyMeasurable.integral_prod_right'.measurable
  have hm : MeasSym (fun w => matrix (T/2) a l (readAt w)) :=
    ⟨h (fun x => cos x^2) (by fun_prop),h (fun x => sin x*cos x) (by fun_prop),
      h (fun x => sin x^2) (by fun_prop)⟩
  exact hm.spatialM T measurable_const

omit [IsProbabilityMeasure μ] in
theorem plane_track (T a l : ℝ) (q : Point) (ω : Ω) :
    trackPlane T a l q (pathTrack B ω) = plane B T a l q ω := by
  have h (g : ℝ → ℝ) :
      (∫ u in unitTime, g (angle (T/2) a l (readAt (pathTrack B ω)) u)) =
        ∫ u in unitTime, g (angle (T/2) a l (B.path ω) u) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro s hs
    change g (a+l*s+√(T/2)*readAt (pathTrack B ω) s) = _
    rw [readAt,Set.projIcc_of_mem _ hs]; rfl
  unfold trackPlane plane matrix covariance
  rw [h (fun x => cos x^2),h (fun x => sin x*cos x),h (fun x => sin x^2)]

theorem joined_average (hB : BridgeLaw B) (T a l : ℝ) (q : Point) :
    averaged (joined B) T a l q = averaged B T a l q := by
  have h := congrArg (fun m => ∫⁻ w, trackPlane T a l q w ∂m) (sewn_identical B hB)
  simp only [lintegral_map (trackPlane_meas T a l q) (pathTrack_meas _),plane_track] at h
  exact h

end Sew

end Lift
end Vision
end BridgeSpectrum

