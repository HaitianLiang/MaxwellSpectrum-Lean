import DiffProduct

/-! Every unit projection of the batch of continuous drivers is standard Brownian motion. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


def combine (a : Coord n) (w : Drivers n) (s : ℝ) := ∑ i, a i * standard.W (w i) s

theorem combine_joint (a : Coord n) : Measurable (Function.uncurry (combine a)) := by
  change Measurable (fun z : Drivers n × ℝ => ∑ i, a i * standard.W (z.1 i) z.2)
  refine Finset.measurable_sum _ fun i _ => ?_
  have h : Measurable (fun z : Drivers n × ℝ => (z.1 i,z.2)) :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd
  exact (measurable_const (a := a i)).mul (standard.joint.comp h)

theorem combine_finite (a : Coord n) {k : ℕ} (u c : Fin k → ℝ)
    (hu : ∀ j, u j ∈ unitTime) (b : ℝ) :
    ∃ v : ℝ≥0, (v:ℝ) = lengthSq a * (brownVar u c + 2*b*coord u c + b^2) ∧
      (batch n).map (fun w => linearObs u c (combine a w) + b * combine a w 1) =
      gaussianReal 0 v := by
  obtain ⟨v,hv,hl⟩ := standard.finite k u c hu b
  let f := fun x => linearObs u c (standard.W x) + b * standard.W x 1
  have hm : Measurable f :=
    (Finset.measurable_sum _ (fun j _ => measurable_const.mul
      (standard.joint.comp (measurable_id.prodMk measurable_const)))).add
    (measurable_const.mul (standard.joint.comp (measurable_id.prodMk measurable_const)))
  let d : Fin n → ℝ≥0 := fun i => ⟨a i ^ 2,sq_nonneg _⟩ * v
  have h (i) : probability.map (fun x => a i * f x) = gaussianReal 0 (d i) := by
    rw [← show (fun y => a i * y) ∘ f = (fun x => a i * f x) from rfl,
      ← Measure.map_map (show Measurable (fun y : ℝ => a i * y) by fun_prop) hm]
    change probability.map f = _ at hl
    rw [hl,gaussianReal_map_const_mul,mul_zero]
  refine ⟨∑ i, d i,?_,?_⟩
  · simp [d,NNReal.coe_sum,hv,lengthSq,Finset.sum_mul]
  have he (w : Drivers n) : linearObs u c (combine a w) + b * combine a w 1 =
      ∑ i, a i * f (w i) := by
    simp only [linearObs,combine,f,Finset.mul_sum,mul_add,Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    simp only [mul_left_comm]
  simp_rw [he]
  exact batch_gaussian _ (fun _ => measurable_const.mul hm) d h

def unitMotion (a : Coord n) (ha : lengthSq a = 1) : Wiener (batch n) where
  W := combine a
  joint := combine_joint a
  cont w := continuous_finset_sum _ fun i _ => continuous_const.mul (standard.cont _)
  start w := by simp [combine,standard.start]
  finite k u c hu b := by
    simpa only [ha,one_mul] using combine_finite a u c hu b

end Roots
end MaxwellNetwork
