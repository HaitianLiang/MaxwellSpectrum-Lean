import Closure
/-! Passing anchor and lower estimates from a test core to its closure. -/
noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology RealInnerProductSpace
namespace BridgeSpectrum
namespace Core
open Pair
variable {U X : Type*} [AddCommGroup U] [Module ℝ U]
    [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {k : ℕ} (F : Core U (Lp ℝ 2 μ) k)

def test (x : U) : F.domain :=
  ⟨F.jet x,subset_closure (show F.jet x ∈ LinearMap.range F.jet from ⟨x,rfl⟩)⟩

omit [IsFiniteMeasure μ] in
theorem test_dense : DenseRange F.test := by
  intro x
  rw [closure_subtype,← Set.range_comp]
  exact x.property

omit [IsFiniteMeasure μ] in
theorem test_value (x : U) : F.evaluation (F.test x) = F.eval x := by
  change F.jet x 0 = F.eval x
  simp [jet]

omit [IsFiniteMeasure μ] in
theorem test_derivative (x : U) (i : Fin k) : F.derivative i (F.test x) = F.grad i x := by
  change F.jet x i.succ = F.grad i x
  simp [jet]

omit [IsFiniteMeasure μ] in
theorem test_energy (x : U) : energy F.evaluation (F.test x) = ∑ i, ‖F.grad i x‖^2 := by
  simp only [energy, F.graph_norm,add_sub_cancel_left,F.test_derivative]

/-- All estimates on arbitrary tests only use the original, unclosed gradient.
The upper bound uses a single function in the completed domain. -/
structure Bounds {S : Set X} (hS : MeasurableSet S) (c δ b : ℝ) where
  m : 0 < μ.real S
  n : 0 < μ.real Sᶜ
  a : F.domain →L[ℝ] ℝ
  z : F.domain →L[ℝ] ℝ
  one : F.domain
  step : F.domain
  constant : F.evaluation one = ind μ MeasurableSet.univ
  vanishing : ∀ i, F.derivative i one = 0
  d0 : 0 ≤ δ
  b0 : 0 < b
  localize : ∀ x, ‖F.eval x -
    (a (F.test x) • ind μ hS + z (F.test x) • ind μ hS.compl)‖ ≤
    δ * ‖F.eval x‖ + Real.sqrt (b * ∑ i, ‖F.grad i x‖^2)
  lower : ∀ x, c * (a (F.test x) - z (F.test x))^2 ≤ (1+δ)*(∑ i, ‖F.grad i x‖^2)
  trial : ‖F.evaluation step - ind μ hS.compl‖^2 ≤ δ^2 * Pair.variance (μ.real S) (μ.real Sᶜ)
  upper : (∑ i, ‖F.derivative i step‖^2) ≤ (1+δ)*c

variable {F} {S : Set X} {hS : MeasurableSet S} {c δ b : ℝ}
def Bounds.extend (A : F.Bounds hS c δ b) : Tests F.evaluation hS c δ b where
  m := A.m
  n := A.n
  injective := F.evaluation_injective
  a := A.a.toLinearMap
  z := A.z.toLinearMap
  one := A.one
  step := A.step
  constant := A.constant
  null := F.null A.vanishing
  d0 := A.d0
  b0 := A.b0
  test := A.trial
  upper := by
    rw [energy, F.graph_norm,add_sub_cancel_left]
    exact A.upper
  lower := by
    intro y
    let R := fun x : F.domain => c * (A.a x - A.z x)^2 ≤ (1+δ)*energy F.evaluation x
    refine F.test_dense.induction_on (p := R) y ?_ ?_
    · unfold R energy
      exact isClosed_le (by fun_prop) (by fun_prop)
    · intro x
      unfold R
      rw [test_energy]
      exact A.lower x
  localize := by
    intro y
    let R := fun x : F.domain => ‖F.evaluation x - (A.a x • ind μ hS + A.z x • ind μ hS.compl)‖ ≤
      δ * ‖F.evaluation x‖ + Real.sqrt (b * energy F.evaluation x)
    refine F.test_dense.induction_on (p := R) y ?_ ?_
    · unfold R energy
      exact isClosed_le (by fun_prop) (by fun_prop)
    · intro x
      unfold R
      rw [test_value,test_energy]
      exact A.localize x

end Core
end BridgeSpectrum
