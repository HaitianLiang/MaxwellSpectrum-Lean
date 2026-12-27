import DiffReflect

/-! Two distinct contacts with the same deterministic overlap integral. Both reflected legs use the correct lifted endpoints. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


open Pair.Rotating

def otherGate (i j : Fin n) := ray i - gate i j

def otherSide (c : Coord n) (i j : Fin n) :=
  legPair (c-ray i) ((c-gate i j)-(c-ray i)) c ((c-gate i j)-c)

def otherK (i j : Fin n) :=
  (2*√2/π) * (overlap (otherSide (ray i) i j) (otherSide (ray i) j i)).toReal

theorem reflected_start (i j : Fin n) : project (ray i - ray j) = project 0 := by
  obtain ⟨z,hz,h⟩ : (lattice n).r (ray i) (ray j) := Quotient.exact (same_endpoint i j)
  apply Quotient.sound
  exact ⟨z,hz,fun k => by simp [h k]⟩

theorem gate_separation {i j : Fin n} (hij : i ≠ j) :
    project (otherGate i j) ≠ project (gate i j) := by
  intro he
  obtain ⟨z,_,h⟩ : (lattice n).r (otherGate i j) (gate i j) := Quotient.exact he
  have hh := h i
  simp only [otherGate,gate,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.add_apply,ray,
    axis,hij,if_true,if_false] at hh
  have hl : (0:ℝ) < z i := by linarith
  have hu : (z i:ℝ) < 1 := by linarith
  have h₁ : (0:ℤ) < z i := by exact_mod_cast hl
  have h₂ : z i < 1 := by exact_mod_cast hu
  omega

theorem regular_neg {d : Coord n} (hd : regular d) : regular (-d) :=
  fun k => by simpa using hd k

theorem other_regular (hn : 3 ≤ n) {i j : Fin n} (hij : i ≠ j) :
    regular (otherGate i j) ∧ regular (otherGate i j - (ray i - ray j)) ∧
      regular (otherGate i j - ray i) := by
  obtain ⟨h,hi,hj⟩ := gate_regular hn hij
  have h₁ : otherGate i j = -(gate i j - ray i) := by unfold otherGate; abel
  rw [show otherGate i j - (ray i - ray j) = -(gate i j - ray j) by unfold otherGate; abel,
    show otherGate i j - ray i = -(gate i j) by unfold otherGate; abel,h₁]
  exact ⟨regular_neg hi,regular_neg hj,regular_neg h⟩

theorem otherSide_reflect (c : Coord n) (i j : Fin n) (x : Space n) :
    otherSide c i j (reflectSpace c x) = gateSide i j x := by
  have h := reflected_leg 0 (gate i j) c x
  rw [sub_zero] at h
  unfold otherSide gateSide legPair
  rw [show c-gate i j-(c-ray i) = -(gate i j-ray i) by abel,
    show c-gate i j-c = -(gate i j) by abel,reflected_leg,h,mul_comm]

theorem two_gate_equal (i j : Fin n) : otherK i j = weightK i j := by
  have hm (p q : Fin n) : Measurable (otherSide (ray i) p q) := legPair_meas _ _ _ _
  have h := (space_volume (ray i)).lintegral_comp (halfProduct_meas (hm i j) (hm j i))
  simp only [otherSide_reflect] at h
  exact congrArg (fun a : ℝ≥0∞ => (2*√2/π)*a.toReal) h.symm

end Roots
end MaxwellNetwork
