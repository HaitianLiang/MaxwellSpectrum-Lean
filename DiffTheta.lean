import DiffLattice

/-! The wrapped angular weight. It is everywhere positive, periodic and bounded independently of the lift. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


def radial (t : ℝ) (x : Coord n) := ENNReal.ofReal (exp (-lengthSq x / (2*t)))
def wrapped (t : ℝ) (x : Coord n) := ∑' k : Shift n, radial t (x + shift k)

theorem radial_meas (t : ℝ) : Measurable (radial (n := n) t) := by
  unfold radial lengthSq
  fun_prop

theorem wrapped_meas (t : ℝ) : Measurable (wrapped (n := n) t) :=
  Measurable.ennreal_tsum fun k =>
    (radial_meas _).comp (measurable_id.add_const (shift k))

theorem radial_pos (t : ℝ) (x : Coord n) : 0 < radial t x :=
  ENNReal.ofReal_pos.mpr (exp_pos _)

theorem radial_factor (t : ℝ) (x : Coord n) : radial t x = ∏ i, bump t (x i) := by
  have h : -lengthSq x / (2*t) = ∑ i, -((x i)^2)/(2*t) := by
    simp only [lengthSq,← sum_div,sum_neg_distrib]
  unfold radial bump
  rw [h,Real.exp_sum,ENNReal.ofReal_prod_of_nonneg (fun _ _ => (exp_pos _).le)]

theorem wrapped_bound {t : ℝ} (ht : 0 < t) (x : Coord n) :
    wrapped t x ≤ integerBound t ^ n := by
  refine (ENNReal.tsum_comp_le_tsum_of_injective (f := fun k : Shift n => k.val)
    Subtype.val_injective (fun z => radial t (x + embed z))).trans ?_
  rw [← lintegral_count,← count_product]
  let f := fun i : Fin n => fun k : ℤ => bump t (x i + k)
  have hm : ∀ i, Measurable (f i) := fun _ => measurable_of_countable _
  simp_rw [radial_factor]
  change (∫⁻ z, ∏ i, f i (z i) ∂Measure.pi (fun _ : Fin n => (Measure.count : Measure ℤ))) ≤ _
  rw [lintegral_blocks _ f hm]
  simp_rw [lintegral_count]
  have h := prod_le_prod' (s := univ) (f := fun i : Fin n => ∑' k, f i k)
    (g := fun _ => integerBound t) (fun i _ => integer_sum_bound ht (x i))
  simpa only [prod_const,card_univ,Fintype.card_fin] using h

theorem wrapped_range {t : ℝ} (ht : 0 < t) (x : Coord n) :
    0 < wrapped t x ∧ wrapped t x < ⊤ := by
  refine ⟨(radial_pos t _).trans_le (ENNReal.le_tsum (0 : Shift n)),?_⟩
  exact (wrapped_bound ht x).trans_lt (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)

theorem wrapped_periodic (t : ℝ) (x : Coord n) (k : Shift n) :
    wrapped t (x + shift k) = wrapped t x := by
  have h (j : Shift n) : x + shift k + shift j = x + shift (k+j) := by rw [shift_add,add_assoc]
  unfold wrapped
  simp_rw [h]
  exact (Equiv.addLeft k).tsum_eq (fun j => radial t (x + shift j))

end Roots
end MaxwellNetwork
