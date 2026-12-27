import WienerPin
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! Uniqueness on continuous path space via characters of finite linear combinations of evaluations. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
open Pair.Rotating

namespace Sew
open scoped ENNReal

abbrev Track := C(↥unitTime,ℝ)
instance trackMeas : MeasurableSpace Track := borel Track
instance trackBorel : BorelSpace Track := ⟨rfl⟩

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ} (A : Wiener μ)

def track (ω : Ω) : Track := ⟨fun u => A.W ω u, (A.cont ω).comp continuous_subtype_val⟩

theorem track_meas : Measurable (track A) := by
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
  exact measurable_pi_lambda _ fun u =>
    A.joint.comp (measurable_id.prodMk (measurable_const (a := (u.1:ℝ))))

def obsSpace := Submodule.span ℝ (range (fun u : ↥unitTime =>
  (ContinuousMap.evalCLM ℝ u : Track →L[ℝ] ℝ)))

def pairing : Track →ₗ[ℝ] obsSpace →ₗ[ℝ] ℝ where
  toFun w :=
    { toFun := fun F => F.val w
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_add' := by intro f g; ext F; exact F.val.map_add f g
  map_smul' := by intro c f; ext F; exact F.val.map_smul c f

theorem separate (w : Track) (hw : w ≠ 0) : pairing w ≠ 0 := by
  intro he
  apply hw
  apply ContinuousMap.ext
  intro u
  let F : obsSpace := ⟨ContinuousMap.evalCLM ℝ u,Submodule.subset_span (mem_range_self u)⟩
  exact LinearMap.congr_fun he F

theorem pairing_cont : Continuous (fun z : Track × obsSpace => pairing z.1 z.2) :=
  (continuous_subtype_val.comp continuous_snd).clm_apply continuous_fst

theorem finite_obs (F : obsSpace) :
    ∃ (n : ℕ) (u : Fin n → ↥unitTime) (c : Fin n → ℝ),
      ∀ w : Track, F.val w = ∑ i, c i*w (u i) := by
  obtain ⟨a,ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp F.property
  let e := (Fintype.equivFin ↥a.support).symm
  refine ⟨_,fun i => (e i).val,fun i => a (e i).val,?_⟩
  intro w
  rw [← ha,Finsupp.sum,ContinuousLinearMap.sum_apply,← Finset.sum_coe_sort]
  exact (e.sum_comp (fun u : ↥a.support => a u.val * w u.val)).symm


variable (D : Wiener ν)

theorem same_obs (F : obsSpace) :
    (μ.map (track A)).map F.val = (ν.map (track D)).map F.val := by
  obtain ⟨n,u,c,hu⟩ := finite_obs F
  obtain ⟨v,hv,ha⟩ := A.finite n (fun i => u i) c (fun i => (u i).property) 0
  obtain ⟨v',hv',hd⟩ := D.finite n (fun i => u i) c (fun i => (u i).property) 0
  have hvv : v = v' := by ext; exact hv.trans hv'.symm
  simp only [zero_mul,add_zero,hvv] at ha hd
  rw [Measure.map_map F.val.continuous.measurable (track_meas A),
    Measure.map_map F.val.continuous.measurable (track_meas D)]
  change μ.map (fun ω => F.val (track A ω)) = ν.map (fun ω => F.val (track D ω))
  simp_rw [hu]
  exact ha.trans hd.symm

theorem wiener_unique [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    μ.map (track A) = ν.map (track D) := by
  refine MeasureTheory.ext_of_integral_char_eq (V := Track) (W := ↥obsSpace) (e := Real.probChar)
    (L := pairing) Real.continuous_probChar Real.probChar_ne_one separate pairing_cont ?_
  intro F
  let e := fun x : ℝ => (probChar x : ℂ)
  have he : Continuous e := continuous_subtype_val.comp continuous_probChar
  change (∫ w, e (F.val w) ∂μ.map (track A)) = ∫ w, e (F.val w) ∂ν.map (track D)
  rw [← integral_map F.val.continuous.measurable.aemeasurable he.aestronglyMeasurable,
    ← integral_map F.val.continuous.measurable.aemeasurable he.aestronglyMeasurable,
    same_obs A D]

theorem restore_law [IsProbabilityMeasure μ] :
    (stdLaw.prod μ).map (track (reconstructed A)) = μ.map (track A) :=
  wiener_unique _ _

end Sew

end Lift
end Vision
end BridgeSpectrum

