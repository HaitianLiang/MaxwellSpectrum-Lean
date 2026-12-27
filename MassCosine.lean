import MassWells
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! A periodic separator attaining the angular barrier up to an arbitrary strict margin. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


open scoped ContDiff

def phaseScore (i : Fin n) (y : Coord n) := -cos (2*π*(y i + 1/(2*n)))

theorem phase_period (i : Fin n) (y : Coord n) (z : Label n) :
    phaseScore i (y + embed z) = phaseScore i y := by
  have h : 2*π*((y+embed z) i + 1/(2*n)) =
      2*π*(y i+1/(2*n)) + (z i:ℝ)*(2*π) := by
    simp only [Pi.add_apply,embed]
    ring
  rw [phaseScore,h,cos_add_int_mul_two_pi]
  rfl

def torusScore (i : Fin n) : Torus n → ℝ := Quotient.lift (phaseScore i) (by
  intro x y h
  obtain ⟨z,_,hz⟩ := h
  have he : x = y + embed z := funext fun j =>
    (sub_eq_iff_eq_add.mp (hz j)).trans (add_comm _ _)
  rw [he,phase_period])

theorem phase_smooth (i : Fin n) : ContDiff ℝ ∞ (phaseScore i) := by
  exact (contDiff_const.mul ((contDiff_apply ℝ ℝ i).add contDiff_const)).cos.neg

theorem score_meas (i : Fin n) : Measurable (torusScore i) :=
  measurable_from_quotient.mpr (phase_smooth i).continuous.measurable

def margin (ρ : ℝ) := (cos (π*ρ))^2

theorem positive_cos {ρ : ℝ} (hp : 0 < ρ) (hr : ρ < 1/2) : 0 < cos (π*ρ) := by
  apply Real.cos_pos_of_mem_Ioo
  constructor
  · linarith [mul_pos Real.pi_pos hp,Real.pi_pos]
  linarith [mul_lt_mul_of_pos_left hr Real.pi_pos]

theorem margin_pos {ρ : ℝ} (hp : 0 < ρ) (hr : ρ < 1/2) : 0 < margin ρ :=
  pow_pos (positive_cos hp hr) _

theorem cos_lower {ρ u : ℝ} (hr : ρ < 1/2) (hu : |u| ≤ ρ) : cos (π*ρ) ≤ cos (π*u) := by
  rw [← Real.cos_abs (π*u),abs_mul,abs_of_pos Real.pi_pos]
  exact cos_le_cos_of_nonneg_of_le_pi (by positivity)
    (by linarith [mul_lt_mul_of_pos_left hr Real.pi_pos,Real.pi_pos])
    (mul_le_mul_of_nonneg_left hu Real.pi_pos.le)

theorem pair_margin {ρ u v : ℝ} (hp : 0 < ρ) (hr : ρ < 1/2) (hu : u^2+v^2 < ρ^2/2) :
    margin ρ < cos (2*π*u)+cos (2*π*v) := by
  have h (x : ℝ) (hx : x^2 ≤ 2*(u^2+v^2)) : |x| ≤ ρ :=
    le_of_sq_le_sq (by rw [sq_abs]; linarith) hp.le
  have h₁ := cos_lower hr (h (u+v) (by nlinarith [sq_nonneg (u-v)]))
  have h₂ := cos_lower hr (h (u-v) (by nlinarith [sq_nonneg (u+v)]))
  have h₃ := positive_cos hp hr
  rw [Real.cos_add_cos,show (2*π*u + 2*π*v)/2=π*(u+v) by ring,
    show (2*π*u - 2*π*v)/2=π*(u-v) by ring,margin]
  nlinarith [mul_le_mul h₁ h₂ h₃.le (h₃.le.trans h₁),sq_pos_of_pos h₃]

theorem phase_margin {ρ : ℝ} (hp : 0 < ρ) (hr : ρ < 1/2) (y : Coord n) (i : Fin n)
    (hy : lengthSq (y - halfRay i) < ρ^2/2) (j : Fin n) (hj : j ≠ i) :
    margin ρ < phaseScore i y - phaseScore j y := by
  let u := y - halfRay i
  have h : (u i)^2+(u j)^2 < ρ^2/2 := by
    have he := sum_le_sum_of_subset_of_nonneg (f := fun k => (u k)^2)
      (subset_univ {i,j}) (fun _ _ _ => sq_nonneg _)
    rw [sum_pair hj.symm] at he
    exact he.trans_lt hy
  have hp' : (n:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Fin.pos i))
  have hi : 2*π*(y i + 1/(2*n)) = 2*π*u i + π := by
    simp only [u,Pi.sub_apply,halfRay,Pi.smul_apply,smul_eq_mul,ray,axis,if_true]
    field_simp
    ring
  have hj' : 2*π*(y j + 1/(2*n)) = 2*π*u j := by
    simp only [u,Pi.sub_apply,halfRay,Pi.smul_apply,smul_eq_mul,ray,axis,if_neg hj]
    field_simp
  rw [phaseScore,phaseScore,hi,hj',Real.cos_add_pi,neg_neg,sub_neg_eq_add]
  exact pair_margin hp hr h

end Roots
end MaxwellNetwork
