import CapacityLimit

/-! A concrete integrable conductance obtained by capping inverse resistance with adjacent slab masses. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
namespace Trial
open Pair
open Sew Sew.Regularity
open scoped ENNReal

open Radial

variable {K : Kernel Pose} (p : Parameters K) (hK : SmoothKernel K)
    {a b τ : ℝ}

def inside := {q : Point | q.1^2 + q.2^2 < 1}

theorem inside_meas : MeasurableSet inside :=
  (isOpen_lt (show Continuous (fun q : Point => q.1^2+q.2^2) by fun_prop)
    continuous_const).measurableSet

theorem inside_pose (q : Point) (hq : q ∈ inside) (x : ℝ) : pose q x ∈ outsideᶜ := by
  change ¬ 2 ≤ 1+(q.1^2+q.2^2)
  linarith only [show q.1^2+q.2^2 < 1 from hq]

def slabMass (l r : ℝ) (q : Point) := ∫ x in Icc l r, p.density (pose q x)

theorem slabMass_nn (l r : ℝ) (q : Point) : 0 ≤ slabMass p l r q :=
  integral_nonneg fun _ => (p.density_pos _).le

def capped (τ a b l r m n : ℝ) (q : Point) :=
  inside.indicator (fun y => min (resistance p y a b)⁻¹
    (min (τ*slabMass p l r y) (τ*slabMass p m n y))) q

omit hK in
theorem density_integrable (hvol : K.vol = (volume : Measure Pose).restrict fundamental) :
    Integrable p.density base := by
  have h := p.integrate hvol (fun _ => 1)
  simp only [mul_one,integral_const,smul_eq_mul,measureReal_univ_eq_one] at h
  classical
  by_contra hn
  rw [integral_undef hn] at h
  norm_num at h

include hK

theorem slabMass_int (hvol : K.vol = (volume : Measure Pose).restrict fundamental)
    {l r : ℝ} (hs : Icc l r ⊆ Ico 0 π) : Integrable (slabMass p l r) := by
  let ν := (volume : Measure ℝ).restrict (Ico 0 π)
  let e := MeasurableEquiv.prodAssoc (α := ℝ) (β := ℝ) (γ := ℝ)
  have h : MeasurePreserving e ((volume : Measure Point).prod ν) base := by
    rw [base_prod]; exact measurePreserving_prodAssoc _ _ _
  have hi := (h.integrable_comp (p.weight hK).C1.continuous.aestronglyMeasurable).mpr
    (density_integrable p hvol)
  have hm : (volume : Measure Point).prod ((volume : Measure ℝ).restrict (Icc l r)) ≤
      (volume : Measure Point).prod ν :=
    by
      unfold ν
      have aux (s : Set ℝ) : (volume : Measure Point).prod ((volume : Measure ℝ).restrict s) =
          ((volume : Measure Point).prod (volume : Measure ℝ)).restrict (univ ×ˢ s) := by
        rw [← Measure.prod_restrict,Measure.restrict_univ]
      rw [aux,aux]
      exact Measure.restrict_mono (Set.prod_mono (Subset.refl _) hs) le_rfl
  exact (hi.mono_measure hm).integral_prod_left

theorem slabMass_meas (l r : ℝ) : Measurable (slabMass p l r) := by
  have hm : Measurable (fun y : Point × ℝ => p.density (pose y.1 y.2)) :=
    (p.weight hK).C1.continuous.measurable.comp (by unfold pose; fun_prop)
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem capped_spec (ht : 0 ≤ τ) (hab : a < b) (l r m n : ℝ) (q : Point) :
    0 ≤ capped p τ a b l r m n q ∧ capped p τ a b l r m n q ≤ (resistance p q a b)⁻¹ ∧
    capped p τ a b l r m n q ≤ τ*slabMass p l r q ∧
    capped p τ a b l r m n q ≤ τ*slabMass p m n q := by
  have h₁ := (inv_pos.mpr (resistance_pos p hK q hab)).le
  have h₂ := mul_nonneg ht (slabMass_nn p l r q)
  have h₃ := mul_nonneg ht (slabMass_nn p m n q)
  by_cases h : q ∈ inside
  · rw [capped,indicator_of_mem h]
    exact ⟨le_min h₁ (le_min h₂ h₃),min_le_left _ _,(min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  · rw [capped,indicator_of_not_mem h]
    exact ⟨le_rfl,h₁,h₂,h₃⟩

theorem capped_int (hvol : K.vol = (volume : Measure Pose).restrict fundamental)
    (ht : 0 ≤ τ) (hab : a < b) {l r : ℝ} (hs : Icc l r ⊆ Ico 0 π) (m n : ℝ) :
    Integrable (capped p τ a b l r m n) := by
  have hr : Measurable (fun q => resistance p q a b) := by
    have hw : Measurable (fun y : Point × ℝ => (p.density (pose y.1 y.2))⁻¹) :=
      ((p.weight hK).C1.continuous.measurable.comp (show Measurable
        (fun y : Point × ℝ => pose y.1 y.2) by unfold pose; fun_prop)).inv
    unfold resistance
    simp only [intervalIntegral.integral_of_le hab.le]
    exact hw.stronglyMeasurable.integral_prod_right'.measurable
  have hm : Measurable (capped p τ a b l r m n) :=
    (hr.inv.min ((measurable_const.mul (slabMass_meas p hK l r)).min
      (measurable_const.mul (slabMass_meas p hK m n)))).indicator inside_meas
  refine ((slabMass_int p hK hvol hs).const_mul τ).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun q => ?_)
  have h := capped_spec p hK ht hab l r m n q
  rw [Real.norm_of_nonneg h.1]
  exact h.2.2.1

end Trial
end Lift
end Vision
end BridgeSpectrum
