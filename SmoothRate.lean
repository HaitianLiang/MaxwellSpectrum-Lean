import SharpGap

/-! The sharp constant on smooth, spatially compact, periodic functions agrees with the closed form gap when attained. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
open Pair.Rotating

namespace Sew
open scoped ENNReal

open Pair

def smoothRates (ν : Measure Pose) : Set ℝ :=
  {g | ∀ f : smooth, g * (∫ z, (f.val z - ∫ w, f.val w ∂ν)^2 ∂ν) ≤
    ∑ i : Fin 2, ∫ z, (fderiv ℝ f.val z (direction i z))^2 ∂ν}

def smoothGap (ν : Measure Pose) := sSup (smoothRates ν)

variable {ν : Measure Pose} [IsProbabilityMeasure ν] {h : chart ν} (R : Regular h)

theorem smooth_variance (f : smooth) :
    integratedVariance ((closedFrame R).evaluation ((closedFrame R).test f)) =
      ∫ z, (f.val z - ∫ w, f.val w ∂ν)^2 ∂ν := by
  rw [Core.test_value,integratedVariance]
  have he : ((closedFrame R).eval f : Pose → ℝ) =ᵐ[ν] f.val := (mem_value h f).coeFn_toLp
  rw [integral_congr_ae he,show ν.real univ = 1 by simp,div_one]
  apply integral_congr_ae
  filter_upwards [he] with z hz
  rw [hz]

theorem variance_continuous :
    Continuous (integratedVariance (μ := ν)) := by
  let I := ContinuousLinearMap.id ℝ (Lp ℝ 2 ν)
  have he : integratedVariance (μ := ν) = BridgeSpectrum.variance I (ind ν MeasurableSet.univ) :=
    funext fun x => (variance_integral (L := I) (one := ind ν MeasurableSet.univ) rfl x).symm
  rw [he]
  unfold BridgeSpectrum.variance centered
  fun_prop

theorem rate_iff_closed (g : ℝ) :
    g ∈ smoothRates ν ↔ ∀ x, g * integratedVariance ((closedFrame R).evaluation x) ≤
      horizontal (closedFrame R).derivative x := by
  let F := closedFrame R
  have he (x : F.domain) := (horizontal_energy (L := F.evaluation) (Y := F.derivative)
    F.graph_norm x).2
  constructor
  · intro hg x
    rw [he]
    let P := fun y : F.domain => g * integratedVariance (F.evaluation y) ≤ energy F.evaluation y
    refine F.test_dense.induction_on (p := P) x ?_ ?_
    · unfold P energy
      exact isClosed_le (continuous_const.mul
        (variance_continuous.comp F.evaluation.continuous)) (by fun_prop)
    · intro f
      change g * integratedVariance ((closedFrame R).evaluation ((closedFrame R).test f)) ≤
        energy (closedFrame R).evaluation ((closedFrame R).test f)
      rw [smooth_variance,smooth_energy]
      exact hg f
  · intro hg f
    have hx := hg ((closedFrame R).test f)
    rw [he,smooth_variance] at hx
    exact hx.trans_eq (smooth_energy R f)

theorem greatest_smooth {g : ℝ}
    (hl : IsLeast (quotients (closedFrame R).evaluation (closedFrame R).derivative) g)
    (hg : ∀ x, g * integratedVariance ((closedFrame R).evaluation x) ≤
      horizontal (closedFrame R).derivative x) :
    IsGreatest (smoothRates ν) g := by
  refine ⟨(rate_iff_closed R g).mpr hg,?_⟩
  intro r hr
  obtain ⟨x,hx,he⟩ := hl.1
  rw [← he,le_div_iff₀ hx]
  exact (rate_iff_closed R r).mp hr x

end Sew
end Lift
end Vision
end BridgeSpectrum
