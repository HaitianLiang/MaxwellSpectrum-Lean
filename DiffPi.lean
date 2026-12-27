import DiffKernel

/-! A nonnegative Fubini formula and a density with respect to product Lebesgue measure. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


theorem lintegral_blocks {X : Type*} [MeasurableSpace X] (m : Fin n → Measure X)
    [∀ i, SigmaFinite (m i)] (f : Fin n → X → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x, ∏ i, f i (x i) ∂Measure.pi m) = ∏ i, ∫⁻ z, f i z ∂m i := by
  induction n with
  | zero => simp [Measure.pi_univ]
  | succ n ih =>
    rw [MeasurePreserving.lintegral_map_equiv _ _
      ((measurePreserving_piFinSuccAbove m 0).symm)]
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
      Fin.prod_univ_succ,Fin.insertNth_zero,Equiv.coe_fn_mk,Fin.cons_succ,
      Fin.zero_succAbove,Fin.cons_zero,cast_eq]
    have hm : Measurable (fun x : Fin n → X => ∏ i, f i.succ (x i)) :=
      Finset.measurable_prod _ fun i _ => (hf _).comp (measurable_pi_apply i)
    rw [lintegral_prod_mul (hf 0).aemeasurable hm.aemeasurable,
      ih (fun i => m i.succ) (fun i => f i.succ) (fun i => hf _)]

theorem product_density {X : Type*} [MeasurableSpace X] (m : Measure X) [SigmaFinite m]
    (f : Fin n → X → ℝ≥0∞) (hf : ∀ i, Measurable (f i))
    [∀ i, SigmaFinite (m.withDensity (f i))] :
    Measure.pi (fun i => m.withDensity (f i)) =
      (Measure.pi (fun _ : Fin n => m)).withDensity (fun x => ∏ i, f i (x i)) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),Measure.restrict_pi_pi,
    lintegral_blocks _ f hf]
  exact prod_congr rfl fun i _ => (withDensity_apply (f i) (hs i)).symm

open Pair.Rotating

def spatialProduct (T : ℝ) (M : Fin n → Sym) (q : Space n) :=
  ∏ i, Sew.spatial T (M i) (q i).1 (q i).2

theorem spatialProduct_meas (T : ℝ) (M : Fin n → Sym) : Measurable (spatialProduct T M) := by
  refine Finset.measurable_prod _ fun i _ => ?_
  have h : MeasSym (fun _ : Space n => M i) :=
    ⟨measurable_const,measurable_const,measurable_const⟩
  exact h.spatialM _ (measurable_pi_apply i)

theorem full_density {T : ℝ} (ht : 0 < T) {M : Fin n → Sym} (h : ∀ i, good (M i)) :
    Measure.pi (fun i => planar T (M i)) = volume.withDensity (spatialProduct T M) := by
  haveI : ∀ i, IsProbabilityMeasure (planar T (M i)) := fun i => planar_prob ht (h i)
  have hm (i) : Measurable (fun q : Point => Sew.spatial T (M i) q.1 q.2) := by
    have he : MeasSym (fun _ : Point => M i) := ⟨measurable_const,measurable_const,measurable_const⟩
    exact he.spatialM _ measurable_id
  haveI : ∀ i, SigmaFinite ((volume : Measure Point).withDensity
      (fun q => Sew.spatial T (M i) q.1 q.2)) := fun i => by
    change SigmaFinite (planar T (M i))
    infer_instance
  exact product_density _ _ hm

end Roots
end MaxwellNetwork
