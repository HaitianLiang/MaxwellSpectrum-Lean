import DiffCenter

/-! Complete finite-dimensional law of the singular vector process on the horizontal hyperplane. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


variable {k : ℕ}

def tensorVar (u c : Fin k → ℝ) (d : Fin k → Fin n) :=
  ∑ i, ∑ j, c i * c j * min (u i) (u j) * (axis (d j) (d i) - 1/(n:ℝ))

theorem tensor_formula (u c : Fin k → ℝ) (d : Fin k → Fin n) :
    (∑ r, brownVar u (fun i => c i * ray (d i) r)) = tensorVar u c d := by
  unfold brownVar tensorVar
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← projection_covariance,mul_sum]
  refine sum_congr rfl fun r _ => ?_
  ring

theorem tensor_law (u c : Fin k → ℝ) (d : Fin k → Fin n) (hu : ∀ i, u i ∈ unitTime) :
    ∃ v : ℝ≥0, (v:ℝ) = tensorVar u c d ∧
      (batch n).map (fun w => ∑ i, c i * noise w (u i) (d i)) = gaussianReal 0 v := by
  let b := fun r i => c i * ray (d i) r
  let f := fun r x => linearObs u (b r) (standard.W x)
  have h (r : Fin n) : ∃ v : ℝ≥0, (v:ℝ) = brownVar u (b r) ∧
      probability.map (f r) = gaussianReal 0 v := by
    simpa [f] using
      standard.finite k u (b r) hu 0
  choose v hv hl using h
  have hm (r) : Measurable (f r) := by
    unfold f linearObs
    refine Finset.measurable_sum _ fun i _ => ?_
    exact measurable_const.mul (standard.joint.comp (measurable_id.prodMk measurable_const))
  refine ⟨∑ r, v r,?_,?_⟩
  · simp only [NNReal.coe_sum,hv]
    exact tensor_formula u c d
  have he (w : Drivers n) : (∑ i, c i * noise w (u i) (d i)) = ∑ r, f r (w r) := by
    simp only [f,b,linearObs,noise_combine,combine,mul_sum,mul_assoc]
    rw [sum_comm]
  simp_rw [he]
  exact batch_gaussian f hm v hl

end Roots
end MaxwellNetwork
