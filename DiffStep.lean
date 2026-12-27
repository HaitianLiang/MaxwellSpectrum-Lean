import DiffCloud
import DiffChart

/-! A samplewise endpoint on the lattice quotient independent of lifts and preserving the total angle. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


open Pair.Rotating Regularity

abbrev Full (n : ℕ) := Torus n × Space n
abbrev State (n : ℕ) := {x : Full n // totalAngle x.1 = 0}

def quotientPoint (x : Cover n) : Full n := (project x.1,x.2)

def jump (t : ℝ) (w : Drivers n) : Coord n := fun i => √t * noise w 1 i

theorem jump_sum (t : ℝ) (w : Drivers n) : ∑ i, jump t w i = 0 := by
  simp only [jump,noise,← mul_sum,center_sum,mul_zero]

theorem joint_apply {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] {F : α → β → γ} {a : δ → α} {b : δ → β}
    (hF : Measurable (Function.uncurry F)) (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun x => F (a x) (b x)) :=
  hF.comp (ha.prodMk hb)

theorem jump_meas (t : ℝ) : Measurable (jump (n := n) t) := by
  refine measurable_pi_lambda _ fun i => ?_
  simp only [jump,noise_combine]
  have h : Measurable (fun w : Drivers n => combine (ray i) w 1) :=
    joint_apply (combine_joint (ray i)) measurable_id measurable_const
  exact measurable_const.mul h

def advance (hn : 3 ≤ n) (t : ℝ) (x : Cover n) (z : Seeds n) : Full n :=
  (project (x.1 + jump t z.1),x.2 + cloud hn t x.1 z)

theorem advance_joint (hn : 3 ≤ n) (t : ℝ) :
    Measurable (Function.uncurry (advance hn t)) := by
  have h : Measurable (fun z : Cover n × Seeds n => cloud hn t z.1.1 z.2) :=
    joint_apply (cloud_meas hn t) measurable_fst.fst measurable_snd
  exact (project_meas.comp (measurable_fst.fst.add ((jump_meas t).comp
    measurable_snd.fst))).prodMk (measurable_fst.snd.add h)

theorem spin_integer {a b : ℝ} {k : ℤ} (h : a-b = (k:ℝ)) (q : Point) :
    spin (2*π*a) q = spin (2*π*b) q := by
  have he : 2*π*a = 2*π*b + (k:ℝ)*(2*π) := by rw [← h]; ring
  simp only [spin,he,cos_add_int_mul_two_pi,sin_add_int_mul_two_pi]

theorem advance_eq (hn : 3 ≤ n) (t : ℝ) (x y : Cover n) (z : Seeds n)
    (h : quotientPoint x = quotientPoint y) : advance hn t x z = advance hn t y z := by
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  obtain ⟨k,hk,he⟩ : (lattice n).r x.1 y.1 := Quotient.exact h₁
  refine Prod.ext (Quotient.sound ?_) ?_
  · refine ⟨k,hk,fun i => ?_⟩
    simp only [Pi.add_apply,add_sub_add_right_eq_sub,he]
  change x.2 + cloud hn t x.1 z = y.2 + cloud hn t y.1 z
  rw [h₂]
  congr 1
  exact funext fun i => spin_integer (he i) _

def originIndex (hn : 3 ≤ n) : Fin n := ⟨0,by omega⟩
def liftState (hn : 3 ≤ n) (x : Full n) : Cover n := (representative (originIndex hn) x.1,x.2)

theorem liftState_meas (hn : 3 ≤ n) : Measurable (liftState hn) :=
  ((rep_meas _).comp measurable_fst).prodMk measurable_snd

theorem liftState_spec (hn : 3 ≤ n) (x : Full n) : quotientPoint (liftState hn x) = x :=
  Prod.ext (rep_spec _ _) rfl

def update (hn : 3 ≤ n) (t : ℝ) (x : Full n) := advance hn t (liftState hn x)

theorem update_project (hn : 3 ≤ n) (t : ℝ) (x : Cover n) (z : Seeds n) :
    update hn t (quotientPoint x) z = advance hn t x z :=
  advance_eq _ _ _ _ _ (liftState_spec hn _)

theorem total_update (hn : 3 ≤ n) (t : ℝ) (x : Full n) (z : Seeds n) :
    totalAngle (update hn t x z).1 = totalAngle x.1 := by
  conv => rhs; rw [← liftState_spec hn x]
  change (∑ i, ((liftState hn x).1 + jump t z.1) i) = ∑ i, (liftState hn x).1 i
  simp only [Pi.add_apply,sum_add_distrib,jump_sum,add_zero]

end Roots
end MaxwellNetwork
