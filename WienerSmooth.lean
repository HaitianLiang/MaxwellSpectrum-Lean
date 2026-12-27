import SmoothRate

/-! A direct statement on the normalized midpoint law. No choice of parameter family occurs in the result. -/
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

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Wiener μ) {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot]
    {T r : ι → ℝ} {ρ : ℝ}

def criticalLaw (t a : ℝ) := law (pinned A) t (π/2-t*a)

theorem wiener_smooth_gap (ht : Tendsto T l (𝓝[>] 0)) (hr : Tendsto r l (𝓝 ρ)) :
    Tendsto (fun i => T i ^ ((3:ℝ)/2) * exp (π^2/(8*T i)) * smoothGap (criticalLaw A (T i) (r i)))
      l (𝓝 (16*√(2*(π^2-4)/(π*(3*π^2-4))) * Real.cosh (π*ρ/2))) ∧
    ∀ᶠ i in l, IsProbabilityMeasure (criticalLaw A (T i) (r i)) ∧
      0 < smoothGap (criticalLaw A (T i) (r i)) ∧
      IsGreatest (smoothRates (criticalLaw A (T i) (r i))) (smoothGap (criticalLaw A (T i) (r i))) := by
  obtain ⟨_,_,_,_,p,hp,htg,hg⟩ := wiener_sharp_gap A ht hr
  let F := fun i => frame rfl (smooth_explicit (pinned A) (Regularity.twice_wiener A)) (p i)
  let g := fun i => gap (F i).evaluation (F i).derivative
  have hh : ∀ᶠ i in l, IsProbabilityMeasure (criticalLaw A (T i) (r i)) ∧
      0 < g i ∧ IsGreatest (smoothRates (criticalLaw A (T i) (r i))) (g i) := by
    filter_upwards [hp,hg] with i hi hj
    unfold criticalLaw
    rw [← hi.2.2]
    exact ⟨inferInstance,hj.1,greatest_smooth
      ((p i).regular rfl (smooth_explicit _ _)) hj.2.1 hj.2.2.1⟩
  constructor
  · refine htg.congr' ?_
    filter_upwards [hh] with i hi
    rw [smoothGap,hi.2.2.csSup_eq]
  · filter_upwards [hh] with i hi
    rw [smoothGap,hi.2.2.csSup_eq]
    exact hi

end Sew
end Lift
end Vision
end BridgeSpectrum
