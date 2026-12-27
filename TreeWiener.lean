import TreeGaussian

/-! An explicit continuous Wiener process on a countable Gaussian product, with a separate endpoint coordinate. -/
noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal
namespace BridgeSpectrum
namespace Vision
namespace Lift
namespace Sew
namespace WienerTree

abbrev Sample := ℝ × Tree
def probability : Measure Sample := stdLaw.prod source
instance probability_one : IsProbabilityMeasure probability := by unfold probability; infer_instance

def standard : Wiener probability where
  W := restore pinnedPath
  joint := restore_joint _
  cont := restore_cont _
  start := by intro z; simp [restore,pinnedPath.pin0]
  finite := by
    intro k u c hu b
    obtain ⟨v,hv,he⟩ := full_law k u c hu
    let d := coord u c + b
    have hd := gaussianReal_map_const_mul (μ := 0) (v := 1) d
    rw [mul_zero] at hd
    have hm : Measurable (fun ω => linearObs u c (pinnedPath.path ω)) := by
      unfold linearObs
      exact Finset.measurable_sum _ (fun i _ =>
        measurable_const.mul (pinnedPath.noise.at_time (u i)))
    have hr := sum_normal (m := stdLaw) (n := source) (f := fun a => d*a)
      (g := fun ω => linearObs u c (pinnedPath.path ω)) (by fun_prop) hm hd he
    refine ⟨_,?_,Eq.trans (congrArg (Measure.map · (stdLaw.prod source)) ?_) hr⟩
    · simp only [NNReal.coe_add,NNReal.coe_mul,NNReal.coe_one,hv,pin_identity]
      change d^2*1+(brownVar u c - coord u c ^ 2) = _
      unfold d
      ring
    · funext z
      rw [restore_end]
      simp only [linearObs,restore,mul_add,Finset.sum_add_distrib]
      change _ + _ + _ = (coord u c + b)*z.1 + ∑ i, c i * pinnedPath.path z.2 (u i)
      simp only [coord,add_mul,Finset.sum_mul,mul_assoc]
      ring


theorem wiener_exists : Nonempty (Wiener probability) := ⟨standard⟩

end WienerTree
end Sew
end Lift
end Vision
end BridgeSpectrum
