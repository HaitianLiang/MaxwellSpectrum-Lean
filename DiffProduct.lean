import RootTorus
import ItoMaxwell
import Mathlib.MeasureTheory.Integral.Pi

/-! Finite products of the explicitly constructed Wiener space and the characteristic function of a linear observation. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


abbrev Drivers (n : ℕ) := Fin n → Sample
def batch (n : ℕ) : Measure (Drivers n) := Measure.pi fun _ => probability
instance batch_prob (n : ℕ) : IsProbabilityMeasure (batch n) := by
  unfold batch
  infer_instance

theorem prod_integral (g : Fin n → Sample → ℂ) :
    (∫ w, ∏ i, g i (w i) ∂batch n) = ∏ i, ∫ x, g i x ∂probability := by
  letI : MeasureSpace Sample := ⟨probability⟩
  haveI : SigmaFinite (volume : Measure Sample) := by
    change SigmaFinite probability
    infer_instance
  exact integral_fin_nat_prod_eq_prod (E := fun _ : Fin n => Sample) g

theorem product_law {Y : Type*} [MeasurableSpace Y] (f : Fin n → Sample → Y)
    (hf : ∀ i, Measurable (f i)) :
    (batch n).map (fun w i => f i (w i)) = Measure.pi (fun i => probability.map (f i)) := by
  haveI : ∀ i, IsProbabilityMeasure (probability.map (f i)) :=
    fun i => isProbabilityMeasure_map (hf i).aemeasurable
  symm
  apply Measure.pi_eq
  intro s hs
  have h : Measurable (fun w : Drivers n => fun i => f i (w i)) :=
    measurable_pi_lambda _ fun i => (hf i).comp (measurable_pi_apply i)
  rw [Measure.map_apply h (MeasurableSet.univ_pi hs)]
  change (Measure.pi (fun _ : Fin n => probability)) (Set.univ.pi (fun i => f i ⁻¹' s i)) = _
  rw [Measure.pi_pi]
  exact prod_congr rfl fun i _ => (Measure.map_apply (hf i) (hs i)).symm

theorem batch_gaussian (f : Fin n → Sample → ℝ) (hf : ∀ i, Measurable (f i))
    (v : Fin n → ℝ≥0) (hv : ∀ i, probability.map (f i) = gaussianReal 0 (v i)) :
    (batch n).map (fun w => ∑ i, f i (w i)) = gaussianReal 0 (∑ i, v i) := by
  apply Measure.ext_of_charFun
  funext t
  let e := fun x : ℝ => Complex.exp (t*x*Complex.I)
  have he : Continuous e := by unfold e; fun_prop
  have hf' : Measurable (fun w : Drivers n => ∑ i, f i (w i)) :=
    Finset.measurable_sum _ fun i _ => (hf i).comp (measurable_pi_apply i)
  have h : charFun ((batch n).map (fun w => ∑ i, f i (w i))) t =
      ∏ i, charFun (probability.map (f i)) t := by
    simp only [charFun_apply_real]
    change (∫ x, e x ∂(batch n).map _) = ∏ i, ∫ x, e x ∂probability.map (f i)
    rw [integral_map hf'.aemeasurable he.aestronglyMeasurable]
    refine Eq.trans ?_ ((prod_integral (fun i x => e (f i x))).trans ?_)
    · apply integral_congr_ae
      refine Eventually.of_forall fun w => ?_
      simp only [e,Complex.ofReal_sum,Finset.mul_sum,Finset.sum_mul,Complex.exp_sum]
    exact prod_congr rfl fun i _ =>
      (integral_map (hf i).aemeasurable he.aestronglyMeasurable).symm
  rw [h]
  simp only [hv,charFun_gaussianReal,← Complex.exp_sum]
  congr 1
  push_cast
  simp [Finset.sum_div,Finset.sum_mul,Finset.mul_sum,Finset.sum_neg_distrib]

end Roots
end MaxwellNetwork
