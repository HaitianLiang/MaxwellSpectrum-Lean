import DiffLinear

/-! The horizontal projection, its covariance tensor and its normalised one-dimensional marginals. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


def center (x : Coord n) : Coord n := fun i => x i - (∑ j, x j)/n

theorem center_sum (x : Coord n) : ∑ i, center x i = 0 := by
  by_cases h : n = 0
  · subst n
    simp
  have h' : (n:ℝ) ≠ 0 := by exact_mod_cast h
  simp only [center,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

theorem center_fixed {x : Coord n} (hx : ∑ i, x i = 0) : center x = x := by
  ext i
  simp [center,hx]

theorem center_perm (x : Coord n) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    center (x ∘ σ) i = center x (σ i) := by simp [center,Equiv.sum_comp σ x]

theorem center_row (x : Coord n) (i : Fin n) :
    ∑ j, ray i j * x j = center x i := by
  simp only [ray,sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum]
  simp [axis,center,div_eq_mul_inv,mul_comm]

theorem projection_covariance (i j : Fin n) :
    ∑ k, ray i k * ray j k = axis j i - 1/(n:ℝ) := by
  rw [center_row,center_fixed (ray_sum j)]
  rfl

def noise (w : Drivers n) (s : ℝ) := center (fun i => standard.W (w i) s)

theorem noise_combine (w : Drivers n) (s : ℝ) (i : Fin n) :
    noise w s i = combine (ray i) w s := (center_row _ i).symm

def deviation (n : ℕ) := √(1-1/(n:ℝ))

theorem deviation_pos (hn : 3 ≤ n) : 0 < deviation n :=
  sqrt_pos.mpr (by linarith [(reciprocal hn).2])

def unitRay (i : Fin n) : Coord n := fun j => ray i j / deviation n

theorem unitRay_length (hn : 3 ≤ n) (i : Fin n) : lengthSq (unitRay i) = 1 := by
  have h : 0 < 1 - 1/(n:ℝ) := by linarith [(reciprocal hn).2]
  simp only [lengthSq,unitRay,div_pow,← Finset.sum_div]
  change lengthSq (ray i) / deviation n ^ 2 = 1
  rw [ray_length,deviation,Real.sq_sqrt h.le,div_self h.ne']

def angularDriver (hn : 3 ≤ n) (i : Fin n) := unitMotion _ (unitRay_length hn i)

theorem angular_scale (hn : 3 ≤ n) (i : Fin n) (w : Drivers n) (s : ℝ) :
    deviation n * (angularDriver hn i).W w s = noise w s i := by
  rw [noise_combine]
  change deviation n * combine (unitRay i) w s = _
  simp only [combine,unitRay,mul_sum]
  apply sum_congr rfl
  intro j _
  have hp := (deviation_pos hn).ne'
  field_simp

end Roots
end MaxwellNetwork
