import AllTimes
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Differentiating parameter integrals twice with an integrable local majorant. Measurability of the derivatives is derived. -/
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
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

structure Jet (f : Pose → ℝ) (x : Pose) (r : ℝ) : Prop where
  smooth : ContDiff ℝ 2 f
  val : ‖f x‖ ≤ r
  fst : ‖fderiv ℝ f x‖ ≤ r
  snd : ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ r

theorem Jet.nonneg {f : Pose → ℝ} {x : Pose} {r : ℝ} (h : Jet f x r) : 0 ≤ r :=
  (norm_nonneg _).trans h.val

theorem Jet.mono {f : Pose → ℝ} {x : Pose} {r s : ℝ} (h : Jet f x r) (hr : r ≤ s) :
    Jet f x s := ⟨h.smooth,h.val.trans hr,h.fst.trans hr,h.snd.trans hr⟩

theorem deriv_meas {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Ω → Pose → E} (hF : ∀ x, AEStronglyMeasurable (fun ω => F ω x) μ)
    (hd : ∀ᵐ ω ∂μ, Differentiable ℝ (F ω)) (x : Pose) :
    AEStronglyMeasurable (fun ω => fderiv ℝ (F ω) x) μ := by
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  letI : MeasurableSpace (Pose →L[ℝ] E) := borel _
  letI : BorelSpace (Pose →L[ℝ] E) := ⟨rfl⟩
  obtain ⟨s,hs,hdense⟩ := TopologicalSpace.exists_countable_dense Pose
  haveI := hs.to_subtype
  let r := fun D : Pose →L[ℝ] E => fun i : s => D i.1
  have hc : Continuous r := continuous_pi fun i => continuous_id.clm_apply continuous_const
  have hi : Function.Injective r := by
    intro U V e
    have he : s ⊆ {y | U y = V y} := fun y hy => congrFun e (⟨y,hy⟩ : s)
    have h := closure_minimal he (isClosed_eq U.continuous V.continuous)
    exact ContinuousLinearMap.ext fun y => h (hdense y)
  suffices AEMeasurable (fun ω => fderiv ℝ (F ω) x) μ from this.aestronglyMeasurable
  apply (hc.measurableEmbedding hi).aemeasurable_comp_iff.mp
  refine aemeasurable_pi_lambda _ (fun i => ?_)
  let G := fun (n : ℕ) (ω : Ω) => (n:ℝ) • (F ω (x+(n:ℝ)⁻¹ • i.val) - F ω x)
  have hm (n : ℕ) : AEStronglyMeasurable (G n) μ :=
    ((hF _).sub (hF x)).const_smul _
  have ht : Tendsto (fun n : ℕ => ‖(n:ℝ)‖) atTop atTop :=
    tendsto_norm_atTop_atTop.comp tendsto_natCast_atTop_atTop
  exact (aestronglyMeasurable_of_tendsto_ae atTop hm
    (g := fun ω => fderiv ℝ (F ω) x i.val)
    (hd.mono fun ω hω => (hω x).hasFDerivAt.lim i.val ht)).aemeasurable

def LocalControl (F : Ω → Pose → ℝ) (μ : Measure Ω) :=
  ∀ x, ∃ W : Ω → ℝ, Integrable W μ ∧ ∀ᵐ ω ∂μ, ∀ y ∈ ball x 1, Jet (F ω) y (W ω)

theorem integral_two {F : Ω → Pose → ℝ} (hf : ∀ x, AEStronglyMeasurable (fun ω => F ω x) μ)
    (h : LocalControl F μ) :
    ContDiff ℝ 2 (fun x => ∫ ω, F ω x ∂μ) ∧
    (∀ x, fderiv ℝ (fun y => ∫ ω, F ω y ∂μ) x = ∫ ω, fderiv ℝ (F ω) x ∂μ) ∧
    (∀ x, fderiv ℝ (fderiv ℝ (fun y => ∫ ω, F ω y ∂μ)) x =
      ∫ ω, fderiv ℝ (fderiv ℝ (F ω)) x ∂μ) := by
  obtain ⟨_,_,hj⟩ := h 0
  have hs : ∀ᵐ ω ∂μ, ContDiff ℝ 2 (F ω) :=
    hj.mono fun ω hh => (hh 0 (mem_ball_self zero_lt_one)).smooth
  have hd := hs.mono fun _ hω => hω.differentiable (by norm_num)
  have hd' := hs.mono fun _ hω => (hω.fderiv_right (m := 1) (by norm_num)).differentiable le_rfl
  have hm := deriv_meas hf hd
  have hn := deriv_meas (F := fun ω => fderiv ℝ (F ω)) hm hd'
  have h₁ (x : Pose) : HasFDerivAt (fun y => ∫ ω, F ω y ∂μ)
      (∫ ω, fderiv ℝ (F ω) x ∂μ) x := by
    obtain ⟨W,hW,hb⟩ := h x
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun y ω => F ω y)
      (F' := fun y ω => fderiv ℝ (F ω) y) zero_lt_one (Eventually.of_forall hf)
      (hW.mono' (hf x) (hb.mono fun ω hw => (hw x (mem_ball_self zero_lt_one)).val))
      (hm x) (hb.mono fun ω hw y hy => (hw y hy).fst) hW
      (hd.mono fun ω hw y _ => (hw y).hasFDerivAt)
  have h₂ (x : Pose) : HasFDerivAt (fun y => ∫ ω, fderiv ℝ (F ω) y ∂μ)
      (∫ ω, fderiv ℝ (fderiv ℝ (F ω)) x ∂μ) x := by
    obtain ⟨W,hW,hb⟩ := h x
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun y ω => fderiv ℝ (F ω) y)
      (F' := fun y ω => fderiv ℝ (fderiv ℝ (F ω)) y) zero_lt_one (Eventually.of_forall hm)
      (hW.mono' (hm x) (hb.mono fun ω hw => (hw x (mem_ball_self zero_lt_one)).fst))
      (hn x) (hb.mono fun ω hw y hy => (hw y hy).snd) hW
      (hd'.mono fun ω hw y _ => (hw y).hasFDerivAt)
  have he := funext fun x => (h₁ x).fderiv
  refine ⟨?_,fun x => (h₁ x).fderiv,?_⟩
  · rw [show (2 : WithTop ℕ∞) = 1+1 by norm_num,contDiff_succ_iff_fderiv,he]
    refine ⟨fun x => (h₁ x).differentiableAt,by simp,?_⟩
    rw [show (1 : WithTop ℕ∞) = 0+1 by simp,contDiff_succ_iff_fderiv,
      funext fun x => (h₂ x).fderiv,contDiff_zero]
    refine ⟨fun x => (h₂ x).differentiableAt,by simp,continuous_iff_continuousAt.mpr ?_⟩
    intro x
    obtain ⟨W,hW,hb⟩ := h x
    apply continuousAt_of_dominated (F := fun y ω => fderiv ℝ (fderiv ℝ (F ω)) y)
      (Eventually.of_forall hn) _ hW
    · exact hs.mono fun ω hw => ((hw.fderiv_right (m := 1) (by norm_num)).continuous_fderiv
        le_rfl).continuousAt
    · exact (eventually_mem_set.mpr (ball_mem_nhds x zero_lt_one)).mono fun y hy => hb.mono fun ω hw => (hw y hy).snd
  · rw [he]
    exact fun x => (h₂ x).fderiv


theorem integrated_jet {F : Ω → Pose → ℝ} (hf : ∀ x, AEStronglyMeasurable (fun ω => F ω x) μ)
    {W : Ω → ℝ} (hw : Integrable W μ) (h : ∀ᵐ ω ∂μ, ∀ x, Jet (F ω) x (W ω)) (x : Pose) :
    Jet (fun y => ∫ ω, F ω y ∂μ) x (∫ ω, W ω ∂μ) := by
  obtain ⟨hc,h₁,h₂⟩ := integral_two hf (fun z => ⟨W,hw,h.mono fun ω hh y _ => hh y⟩)
  refine ⟨hc, norm_integral_le_of_norm_le hw (h.mono fun ω hh => (hh x).val),?_,?_⟩
  · rw [h₁]
    exact norm_integral_le_of_norm_le hw (h.mono fun ω hh => (hh x).fst)
  · rw [h₂]
    exact norm_integral_le_of_norm_le hw (h.mono fun ω hh => (hh x).snd)

end Regularity

end Sew

end Lift
end Vision
end BridgeSpectrum

