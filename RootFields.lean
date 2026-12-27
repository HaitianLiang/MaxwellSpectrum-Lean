import RootLevi

/-! Coordinate Lie brackets for the actual rotating horizontal fields of the root torus. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

def field (v : Data n) (y : Coord n) (i : Fin n) : ℝ × ℝ :=
  (v.2 i*cos (2*π*y i), v.2 i*sin (2*π*y i))

def normal (y : Coord n) (i : Fin n) : ℝ × ℝ :=
  (-sin (2*π*y i),cos (2*π*y i))

def planarDerivative (u v : Data n) (y : Coord n) (i : Fin n) :=
  deriv (fun r : ℝ => field v (y+r • u.1) i) 0

def bracket (u v : Data n) (y : Coord n) (i : Fin n) :=
  planarDerivative u v y i - planarDerivative v u y i

theorem angular_derivative (u v : Data n) (y : Coord n) (i : Fin n) :
    planarDerivative u v y i = (2*π*u.1 i*v.2 i) • normal y i := by
  have he : HasDerivAt (fun r : ℝ => 2*π*(y i + r*u.1 i)) (2*π*u.1 i) 0 := by
    simpa using ((((hasDerivAt_id' (0:ℝ)).mul_const (u.1 i)).const_add (y i)).const_mul (2*π))
  have h := ((he.cos.const_mul (v.2 i)).prodMk (he.sin.const_mul (v.2 i))).deriv
  simp only [planarDerivative,field,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [h]
  ext <;> simp [normal] <;> ring

theorem bracket_formula (u v : Data n) (y : Coord n) (i : Fin n) :
    bracket u v y i = (levi u v i) • normal y i := by
  rw [bracket,angular_derivative,angular_derivative,← sub_smul]
  congr 1
  unfold levi detAt
  ring

theorem transverse_unit (y : Coord n) (i : Fin n) :
    (field (0,axis i) y i).1 * (normal y i).2 -
      (field (0,axis i) y i).2 * (normal y i).1 = 1 := by
  simp only [field,axis,normal,if_true,one_mul]
  nlinarith [sin_sq_add_cos_sq (2*π*y i)]

theorem bracket_nonsplitting (hn : 2 ≤ n) (y : Coord n) (U V : Set (Data n))
    (hu : ∀ a ∈ U, allowed a)
    (hs : ∀ p, allowed p → ∃ a ∈ U, ∃ b ∈ V, a+b = p)
    (hc : ∀ a ∈ U, ∀ b ∈ V, ∀ i, bracket a b y i = 0) :
    (∀ a ∈ U, a = 0) ∨ (∀ b ∈ V, b = 0) := by
  apply no_product hn U V hu hs
  intro a ha b hb
  funext i
  have he := hc a ha b hb i
  rw [bracket_formula] at he
  apply (smul_eq_zero.mp he).resolve_right
  intro hz
  have h := transverse_unit y i
  simp [hz] at h

end Roots
end MaxwellNetwork
