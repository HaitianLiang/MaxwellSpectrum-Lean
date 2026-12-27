import DiffRef

/-! Descent of the spatial density at either endpoint to the torus, with no exceptional lifts. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


open Pair.Rotating

theorem same_lift {x y : Cover n} (h : quotientPoint x = quotientPoint y) :
    ∃ k : Shift n, x = (y.1 + shift k,y.2) := by
  obtain ⟨he,hq⟩ := Prod.mk.inj h
  obtain ⟨z,hz,hd⟩ : (lattice n).r x.1 y.1 := Quotient.exact he
  refine ⟨⟨z,hz⟩,Prod.ext (funext fun i => ?_) hq⟩
  change x.1 i = y.1 i + (z i:ℝ)
  linarith [hd i]

theorem block_periodic (hn : 3 ≤ n) (t : ℝ) (y d : Coord n)
    (k : Shift n) (w : Drivers n) (i : Fin n) :
    pinnedBlocks hn t (y + shift k) d w i = pinnedBlocks hn t y d w i := by
  let a := 2*π*y i
  let l := 2*π*d i
  let β := fluctuation (angularDriver hn i) w
  let φ := Sew.angle (speed n t) a l β
  have he (s) : Sew.angle (speed n t) (2*π*(y+shift k) i) l β s =
      φ s + (k.val i:ℝ)*(2*π) := by
    simp only [Sew.angle,φ,a,Pi.add_apply,shift,embed]
    ring
  change covariance (Sew.angle (speed n t) (2*π*(y+shift k) i) l β) = covariance φ
  unfold covariance
  simp only [he,cos_add_int_mul_two_pi,sin_add_int_mul_two_pi]

theorem profile_periodic (hn : 3 ≤ n) (t : ℝ) (y d : Coord n) (k : Shift n) (q : Space n) :
    profile hn t (y+shift k) d q = profile hn t y d q := by
  simp only [profile,pinWeight,spatialProduct,block_periodic]

theorem density_end (hn : 3 ≤ n) (t : ℝ) (x : Cover n) {b c : Cover n}
    (he : quotientPoint b = quotientPoint c) : density hn t x b = density hn t x c := by
  obtain ⟨k,rfl⟩ := same_lift he
  let F := fun j => radial t (leg x.1 c.1 j) *
    (profile hn t x.1 (leg x.1 c.1 j) (c.2-x.2) / wrapped t c.1)
  refine Eq.trans ?_ ((Equiv.addLeft k).tsum_eq F)
  refine tsum_congr fun j => ?_
  have h : leg x.1 (c.1+shift k) j = leg x.1 c.1 (k+j) := by
    unfold leg
    rw [shift_add]
    abel
  simp only [h,wrapped_periodic]
  rfl

theorem density_start (hn : 3 ≤ n) (t : ℝ) (b : Cover n) {x y : Cover n}
    (he : quotientPoint x = quotientPoint y) : density hn t x b = density hn t y b := by
  obtain ⟨k,rfl⟩ := same_lift he
  let F := fun j => radial t (leg y.1 b.1 j) *
    (profile hn t y.1 (leg y.1 b.1 j) (b.2-y.2) / wrapped t b.1)
  refine Eq.trans ?_ ((Equiv.addLeft (-k)).tsum_eq F)
  refine tsum_congr fun j => ?_
  have hn' : shift (-k) = -shift k := by
    apply eq_neg_of_add_eq_zero_left
    rw [← shift_add,neg_add_cancel,shift_zero]
  have h : leg (y.1+shift k) b.1 j = leg y.1 b.1 (-k+j) := by
    unfold leg
    rw [shift_add,hn']
    abel
  simp only [h,profile_periodic]
  rfl

end Roots
end MaxwellNetwork
