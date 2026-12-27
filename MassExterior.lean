import MassTail

/-! An exterior inequality for the square of an arbitrary smooth test. The radial difference is separated from the exponentially small term. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


open scoped ContDiff

theorem half_test {f : Full n → ℝ} (hf : testClass f) :
    testClass (fun z => f (shrinkPoint (1/2) z)) := by
  let A := fun z : Cover n => (z.1,(1/2:ℝ) • z.2)
  have hA : ContDiff ℝ ∞ A := contDiff_fst.prodMk (contDiff_const.smul contDiff_snd)
  obtain ⟨R,hR,h⟩ := hf.2
  refine ⟨hf.1.comp hA,2*R,by positivity,?_⟩
  intro z hz
  apply h
  change R ≤ ‖(1/2:ℝ) • z.2‖
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  linarith

def radialDifference (f : Full n → ℝ) (x : State n) :=
  f x.val - f (shrinkPoint (1/2) x.val)

theorem exterior_contraction (hn : 3 ≤ n) {T R : ℝ} (ht : 0 < T) (hr : 0 ≤ R)
    {f : Full n → ℝ} (hf : testClass f) :
    (∫ z in exterior n R, (f (shrinkPoint (1/2) z.val))^2 ∂maxwellMeasure hn T) ≤
    exp (-(3/2)*R^2/T) * spatialFactor n * secondMoment hn T f := by
  have h := contracted_tail hn ht hr (g := fun z => ENNReal.ofReal ((f z)^2))
    (((full_test_meas hn hf).pow_const (2:ℕ)).ennreal_ofReal)
  have h₁ : Integrable (fun z => (f z.val)^2) (maxwellMeasure hn T) :=
    (entry_mem hn ht hf none).integrable_sq
  have h₂ : Integrable (fun z => (f (shrinkPoint (1/2) z.val))^2)
      ((maxwellMeasure hn T).restrict (exterior n R)) :=
    (entry_mem hn ht (half_test hf) none).integrable_sq.restrict
  rw [← ofReal_integral_eq_lintegral_ofReal h₂ (ae_of_all _ fun _ => sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal h₁ (ae_of_all _ fun _ => sq_nonneg _),
    ← ENNReal.ofReal_mul (by unfold spatialFactor; positivity),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by unfold spatialFactor; positivity)
      (integral_nonneg fun _ => sq_nonneg _))] at h
  exact h

theorem exterior_l2 (hn : 3 ≤ n) {T R : ℝ} (ht : 0 < T) (hr : 0 ≤ R)
    {f : Full n → ℝ} (hf : testClass f) :
    (∫ z in exterior n R, (f z.val)^2 ∂maxwellMeasure hn T) ≤
      2 * (∫ z in exterior n R, (radialDifference f z)^2 ∂maxwellMeasure hn T) +
      2 * (exp (-(3/2)*R^2/T) * spatialFactor n * secondMoment hn T f) := by
  have h₁ : MemLp (fun z => f z.val) 2 (maxwellMeasure hn T) := entry_mem hn ht hf none
  have h₂ : MemLp (fun z => f (shrinkPoint (1/2) z.val)) 2 (maxwellMeasure hn T) :=
    entry_mem hn ht (half_test hf) none
  have h₃ : Integrable (fun z => (radialDifference f z)^2) (maxwellMeasure hn T) :=
    (h₁.sub h₂).integrable_sq
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (exterior_contraction hn ht hr hf) (by norm_num : (0:ℝ) ≤ 2)))
  rw [← integral_const_mul,← integral_const_mul,← integral_add
    (h₃.restrict.const_mul _) (h₂.integrable_sq.restrict.const_mul _)]
  apply integral_mono h₁.integrable_sq.restrict
    ((h₃.restrict.const_mul _).add (h₂.integrable_sq.restrict.const_mul _))
  intro z
  simp only [radialDifference,Pi.add_apply]
  nlinarith [sq_nonneg (f z.val - 2 * f (shrinkPoint (1/2) z.val))]

end Roots
end MaxwellNetwork
