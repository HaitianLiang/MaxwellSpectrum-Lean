import Disintegration
import LegRepresentation

/-! One real angular period, with spatial integration first. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
open Pair.Rotating

namespace Sew
open scoped ENNReal

def tag (S : Set ℝ) := S.indicator (fun _ => (1:ℝ≥0∞))

theorem tag_measurable {S : Set ℝ} (hS : MeasurableSet S) : Measurable (tag S) :=
  measurable_const.indicator hS

theorem tag_period {S : Set ℝ} (hp : ∀ u, u+π ∈ S ↔ u ∈ S) (x : ℝ) (n : ℤ) :
    tag S (winding x n) = tag S x := by
  have h : Function.Periodic (tag S) π := by
    intro u
    by_cases hu : u ∈ S
    · rw [tag,indicator_of_mem ((hp u).mpr hu),indicator_of_mem hu]
    · rw [tag,indicator_of_not_mem (mt (hp u).mp hu),indicator_of_not_mem hu]
  simpa only [zsmul_eq_mul,winding] using h.zsmul n x

theorem change_chart {f : Pose → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f z ∂base) = ∫⁻ θ in Ico 0 π, ∫⁻ q : Point, f (pose q θ) := by
  let ν := (volume : Measure ℝ).restrict (Ico 0 π)
  have h1 (x : ℝ) : Measurable (fun z : ℝ × ℝ => f (x,z.1,z.2)) :=
    hf.comp (measurable_const.prodMk measurable_id)
  have h2 : Measurable (Function.uncurry (fun x θ : ℝ => ∫⁻ y, f (x,y,θ))) := by
    have h : Measurable (fun z : (ℝ × ℝ) × ℝ => f (z.1.1,z.2,z.1.2)) :=
      hf.comp (by fun_prop)
    exact h.lintegral_prod_right'
  rw [base_prod,lintegral_prod _ hf.aemeasurable]
  calc
    _ = ∫⁻ x : ℝ, ∫⁻ θ, ∫⁻ y, f (x,y,θ) ∂volume ∂ν ∂volume := by
      apply lintegral_congr
      intro x
      exact lintegral_prod_symm _ (h1 x).aemeasurable
    _ = ∫⁻ θ, ∫⁻ x, ∫⁻ y, f (x,y,θ) ∂volume ∂volume ∂ν :=
      lintegral_lintegral_swap h2.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro θ
      have h : Measurable (fun q : Point => f (pose q θ)) := hf.comp (by unfold pose; fun_prop)
      exact (lintegral_prod _ (μ := volume) (ν := volume) h.aemeasurable).symm

variable {K : Kernel Pose}

theorem tagged_integral (hvol : K.vol = (volume : Measure Pose).restrict fundamental)
    {T : ℝ} (ht : 0 < T) (d : ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    (∫⁻ z in angularSet S, K.weight T origin (target d) z ∂K.vol) =
      ∫⁻ θ in Ico 0 π, ∫⁻ q : Point, tag S θ * K.weight T origin (target d) (pose q θ) := by
  rw [← lintegral_indicator (angularSet_measurable hS),hvol]
  have he : (angularSet S).indicator (K.weight T origin (target d)) =
      fun z : Pose => tag S z.2.2 * K.weight T origin (target d) z := by
    ext z
    by_cases h : z.2.2 ∈ S <;> simp [angularSet,tag,h]
  rw [he]
  exact change_chart (((tag_measurable hS).comp (measurable_snd.comp measurable_snd)).mul
    (K.weight_measurable ht _ _))

end Sew

end Lift
end Vision
end BridgeSpectrum

