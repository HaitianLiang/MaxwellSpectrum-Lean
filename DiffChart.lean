import DiffCenter

/-! A measurable section for the lattice quotient, with an exact invariant specifying the horizontal torus. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


def correction (i : Fin n) (y : Coord n) : Label n :=
  fun j => ⌊y j⌋ - (∑ k, ⌊y k⌋) * label i j

theorem correction_sum (i : Fin n) (y : Coord n) : ∑ j, correction i y j = 0 := by
  simp only [correction,sum_sub_distrib,← mul_sum,label_sum,mul_one,sub_self]

def sectionRep (i : Fin n) (y : Coord n) : Coord n := y - embed (correction i y)

theorem sectionRep_eq (i : Fin n) {x y : Coord n} (h : (lattice n).r x y) :
    sectionRep i x = sectionRep i y := by
  obtain ⟨z,hz,h⟩ := h
  have he (j : Fin n) : x j = y j + (z j:ℝ) := by linarith [h j]
  funext j
  simp only [sectionRep,Pi.sub_apply,embed,correction,he,Int.floor_add_intCast,
    sum_add_distrib,hz,add_zero,Int.cast_sub,Int.cast_add,Int.cast_mul]
  ring

def representative (i : Fin n) : Torus n → Coord n :=
  Quotient.lift (sectionRep i) (fun _ _ => sectionRep_eq i)

theorem rep_spec (i : Fin n) (y : Torus n) : project (representative i y) = y := by
  refine Quotient.inductionOn y fun x => ?_
  apply Quotient.sound
  refine ⟨-correction i x,by simp [sum_neg_distrib,correction_sum],?_⟩
  intro k
  change sectionRep i x k - x k = _
  simp [sectionRep,embed]

theorem rep_meas (i : Fin n) : Measurable (representative i) := by
  apply measurable_from_quotient.mpr
  change Measurable (sectionRep i)
  refine measurable_pi_lambda _ fun j => ?_
  have h : Measurable (fun x : Coord n => correction i x j) :=
    (measurable_pi_apply j).floor.sub ((Finset.measurable_sum _ (fun k _ =>
      (measurable_pi_apply k).floor)).mul measurable_const)
  exact (measurable_pi_apply j).sub ((measurable_of_countable (fun z : ℤ => (z:ℝ))).comp h)

theorem project_meas : Measurable (project (n := n)) := measurable_quotient_mk' (s := lattice n)

def totalAngle : Torus n → ℝ :=
  Quotient.lift (fun x : Coord n => ∑ k, x k) (by
    rintro x y ⟨z,hz,h⟩
    apply sub_eq_zero.mp
    rw [← sum_sub_distrib]
    simp only [h,← Int.cast_sum,hz,Int.cast_zero])

theorem total_meas : Measurable (totalAngle (n := n)) := by
  apply measurable_from_quotient.mpr
  change Measurable (fun x : Coord n => ∑ k, x k)
  exact Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)

end Roots
end MaxwellNetwork
