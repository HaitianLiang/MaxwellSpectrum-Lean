import ResistanceLine

/-! Integration of two disjoint conducting strips over the entire plane, with the true bridge weight. -/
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

variable {K : Kernel Pose} (p : Parameters K) (f : smooth)
  (hK : SmoothKernel K) {a b c d : ℝ}

def lineSum (a b c d : ℝ) (q : Point) := lineCost p f q a b + lineCost p f q c d
def lineEnergy (q : Point) := ∫ x in Ico 0 π, vEnergy p f (pose q x)

include hK

theorem double_line (hab : a < b) (hbc : b ≤ c) (hcd : c < d) (hda : d ≤ a+π)
    (q : Point) : lineSum p f a b c d q ≤ lineEnergy p f q := by
  let E := fun x => vEnergy p f (pose q x)
  have hc : Continuous E := (vertical_cont p f hK).comp (pose_cont q)
  have hper : Function.Periodic E π := by
    intro x
    have hh : p.density (pose q (x+π)) = p.density (pose q x) := (p.weight hK).period (pose q x)
    simp only [E,vEnergy,vertical_period,hh]
  have hpos (x : ℝ) : 0 ≤ E x := mul_nonneg (p.density_pos _).le (sq_nonneg _)
  have hadd (x y z : ℝ) : (∫ u in x..y, E u) + (∫ u in y..z, E u) = ∫ u in x..z, E u :=
    intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)
  have he : lineEnergy p f q = ∫ x in a..a+π, E x := by
    rw [hper.intervalIntegral_add_eq a 0,zero_add,intervalIntegral.integral_of_le pi_pos.le,
      ← integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ico]
    rfl
  rw [he,← hadd a d _,← hadd a c d,← hadd a b c]
  unfold lineSum
  have h1 : lineCost p f q a b ≤ ∫ u in a..b, E u := line_inequality p f hK q hab
  have h2 : lineCost p f q c d ≤ ∫ u in c..d, E u := line_inequality p f hK q hcd
  exact le_trans (add_le_add (h1.trans (le_add_of_nonneg_right
    (intervalIntegral.integral_nonneg hbc (fun x _ => hpos x)))) h2)
      (le_add_of_nonneg_right (intervalIntegral.integral_nonneg hda (fun x _ => hpos x)))

theorem vEnergy_int : Integrable (vEnergy p f) base := by
  obtain ⟨R,hR⟩ := f.property.2.2
  have h : Spatial f.val R := ⟨test_C1 f,hR⟩
  apply base_integrable (vertical_cont p f hK) (R := R)
  intro x hx
  simp [vEnergy,differentiate,h.outside_deriv hx]

theorem plane_energy : Integrable (lineEnergy p f) ∧
    (∫ q, lineEnergy p f q) = ∫ z, vEnergy p f z ∂base := by
  let ν := (volume : Measure ℝ).restrict (Ico 0 π)
  let e := MeasurableEquiv.prodAssoc (α := ℝ) (β := ℝ) (γ := ℝ)
  have h : MeasurePreserving e ((volume : Measure Point).prod ν) base := by
    rw [base_prod]
    exact measurePreserving_prodAssoc _ _ _
  have hi := (h.integrable_comp (vertical_cont p f hK).aestronglyMeasurable).mpr (vEnergy_int p f hK)
  refine ⟨hi.integral_prod_left,?_⟩
  rw [← h.integral_comp' (vEnergy p f)]
  exact (integral_prod _ hi).symm

theorem measurable_line (hab : a < b) : Measurable (fun q => lineCost p f q a b) := by
  have hw : Measurable (fun y : Point × ℝ => (p.density (pose y.1 y.2))⁻¹) :=
    ((p.weight hK).C1.continuous.measurable.comp (show Measurable
      (fun y : Point × ℝ => pose y.1 y.2) by unfold pose; fun_prop)).inv
  have hr : Measurable (fun q => resistance p q a b) := by
    unfold resistance
    simp only [intervalIntegral.integral_of_le hab.le]
    exact hw.stronglyMeasurable.integral_prod_right'.measurable
  have hf (x : ℝ) : Measurable (fun q => f.val (pose q x)) :=
    (test_C1 f).continuous.measurable.comp (by unfold pose; fun_prop)
  exact (((hf b).sub (hf a)).pow_const 2).div hr

theorem two_strips (hvol : K.vol = (volume : Measure Pose).restrict fundamental)
    (hab : a < b) (hbc : b ≤ c) (hcd : c < d) (hda : d ≤ a+π) :
    Integrable (lineSum p f a b c d) ∧
    (∫ q, lineSum p f a b c d q) ≤ dirichlet p f := by
  obtain ⟨hi,he⟩ := plane_energy p f hK
  have hm := (measurable_line p f hK hab).add (measurable_line p f hK hcd)
  have hn (q : Point) : 0 ≤ lineSum p f a b c d q := add_nonneg
    (div_nonneg (sq_nonneg _) (resistance_pos p hK q hab).le)
    (div_nonneg (sq_nonneg _) (resistance_pos p hK q hcd).le)
  have h := double_line p f hK hab hbc hcd hda
  have hj : Integrable (lineSum p f a b c d) := by
    refine hi.mono' hm.aestronglyMeasurable (Eventually.of_forall fun q => ?_)
    rw [Real.norm_of_nonneg (hn q)]
    exact h q
  refine ⟨hj,(integral_mono hj hi h).trans ?_⟩
  have hE : (∫ z, vEnergy p f z ∂base) = ∫ z, (differentiate 1 f.val z)^2 ∂p.law :=
    (p.integrate hvol _).symm
  rw [he,hE,dirichlet,Fin.sum_univ_two]
  exact le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)

end Trial
end Lift
end Vision
end BridgeSpectrum
