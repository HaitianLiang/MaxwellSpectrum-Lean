import DiffUpper

/-! A uniform bound for a shifted integer Gaussian sum, tensorisation by counting measure, and the zero-sum lattice. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


def integerCost (t : ℝ) (k : ℤ) := exp (2/(2*t)) * exp (-(1/(2*t)) * |(k:ℝ)|)

theorem integerCost_sum {t : ℝ} (ht : 0 < t) : Summable (integerCost t) := by
  have h := (Real.summable_pow_mul_exp_neg_nat_mul 0 (by positivity : 0 < 1/(2*t))).mul_left
    (exp (2/(2*t)))
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa [integerCost] using h

def integerBound (t : ℝ) := ENNReal.ofReal (∑' k, integerCost t k)

def bump (t x : ℝ) := ENNReal.ofReal (exp (-(x^2)/(2*t)))

theorem integer_sum_bound {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ∑' k : ℤ, bump t (x+k) ≤ integerBound t := by
  let σ := Equiv.addLeft ⌊x⌋
  have he (k : ℤ) : x + (k:ℝ) = Int.fract x + (σ k:ℝ) := by
    change x + (k:ℝ) = Int.fract x + ((⌊x⌋+k:ℤ):ℝ)
    rw [Int.cast_add,← add_assoc,Int.fract_add_floor]
  simp_rw [he]
  rw [Equiv.tsum_eq σ (fun k : ℤ => bump t (Int.fract x + (k:ℝ))),integerBound,
    ENNReal.ofReal_tsum_of_nonneg (fun k => show 0 ≤ integerCost t k by unfold integerCost; positivity)
      (integerCost_sum ht)]
  refine ENNReal.tsum_le_tsum fun k => ENNReal.ofReal_le_ofReal ?_
  unfold integerCost
  rw [← exp_add,Real.exp_le_exp]
  have h : |(k:ℝ)| ≤ (Int.fract x + (k:ℝ))^2 + 2 := by
    rw [abs_le]
    constructor <;> nlinarith [Int.fract_nonneg x,Int.fract_lt_one x,
      sq_nonneg (Int.fract x + (k:ℝ) - 1/2),sq_nonneg (Int.fract x + (k:ℝ) + 1/2)]
  have hp : 0 < 2*t := by positivity
  field_simp
  exact div_le_div_of_nonneg_right (by linarith) hp.le

theorem count_product (n : ℕ) :
    Measure.pi (fun _ : Fin n => (Measure.count : Measure ℤ)) =
      (Measure.count : Measure (Label n)) := by
  apply Measure.ext_of_singleton
  intro x
  have h : {x} = Set.univ.pi (fun i => {x i}) := by
    ext z
    simp [Set.mem_pi,funext_iff]
  rw [Measure.count_singleton,h,Measure.pi_pi]
  simp

def shiftGroup (n : ℕ) : AddSubgroup (Label n) where
  carrier := {z | ∑ i, z i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change ∑ i, x i = 0 at hx
    change ∑ i, y i = 0 at hy
    simp [sum_add_distrib,hx,hy]
  neg_mem' := by
    intro x hx
    change ∑ i, x i = 0 at hx
    simp [sum_neg_distrib,hx]

abbrev Shift (n : ℕ) := ↥(shiftGroup n)
def shift (z : Shift n) := embed z.val

theorem shift_zero : shift (0 : Shift n) = 0 := by
  change embed (0 : Label n) = 0
  ext
  simp [embed]

theorem shift_add (z k : Shift n) : shift (z+k) = shift z + shift k := by
  change embed (z.val+k.val) = _
  ext
  simp [shift,embed]

theorem shift_sum (z : Shift n) : ∑ i, shift z i = 0 := by
  have h : ∑ i, z.val i = 0 := z.property
  simp only [shift,embed,← Int.cast_sum,h,Int.cast_zero]

theorem shift_project (x : Coord n) (z : Shift n) : project (x + shift z) = project x :=
  Quotient.sound ⟨z.val,z.property,fun i => by simp [shift,embed]⟩

end Roots
end MaxwellNetwork
