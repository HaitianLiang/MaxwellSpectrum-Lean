import DiffPeriod

/-! A jointly measurable endpoint density in the two lifted points and a finite upper bound uniform over the starting point. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


open Pair.Rotating

theorem block_meas {X : Type*} [MeasurableSpace X] (hn : 3 ≤ n) (t : ℝ) (i : Fin n)
    {y d : X → Coord n} {w : X → Drivers n} (hy : Measurable y)
    (hd : Measurable d) (hw : Measurable w) :
    MeasSym (fun z => pinnedBlocks hn t (y z) (d z) (w z) i) := by
  let B := pinned (angularDriver hn i)
  let F := fun z : X × ℝ => Sew.angle (speed n t) (2*π*y z.1 i) (2*π*d z.1 i)
    (B.path (w z.1)) z.2
  have hp : Measurable F := by
    have hg : Measurable (fun z : X × ℝ => B.path (w z.1) z.2) :=
      joint_apply B.joint (hw.comp measurable_fst) measurable_snd
    have ha : Measurable (fun z : X × ℝ => y z.1 i) :=
      (measurable_pi_apply i).comp (hy.comp measurable_fst)
    have hl : Measurable (fun z : X × ℝ => d z.1 i) :=
      (measurable_pi_apply i).comp (hd.comp measurable_fst)
    exact ((measurable_const.mul ha).add ((measurable_const.mul hl).mul measurable_snd)).add
      (measurable_const.mul hg)
  have h (g : ℝ → ℝ) (hg : Measurable g) :
      Measurable (fun z => ∫ u in unitTime, g (F (z,u))) :=
    (hg.comp hp).stronglyMeasurable.integral_prod_right'.measurable
  exact ⟨h (fun x => cos x^2) (by fun_prop),h (fun x => sin x*cos x) (by fun_prop),
    h (fun x => sin x^2) (by fun_prop)⟩

theorem profile_joint {X : Type*} [MeasurableSpace X] (hn : 3 ≤ n) (t : ℝ)
    {y d : X → Coord n} {q : X → Space n} (hy : Measurable y)
    (hd : Measurable d) (hq : Measurable q) :
    Measurable (fun z => profile hn t (y z) (d z) (q z)) := by
  have h : Measurable (fun z : X × Drivers n => pinWeight hn t (y z.1) (d z.1) z.2 (q z.1)) := by
    unfold pinWeight spatialProduct
    refine Finset.measurable_prod _ fun i _ => ?_
    exact (block_meas hn t i (hy.comp measurable_fst) (hd.comp measurable_fst) measurable_snd).spatialM
      _ ((measurable_pi_apply i).comp (hq.comp measurable_fst))
  exact h.lintegral_prod_right'

def density (hn : 3 ≤ n) (t : ℝ) (x b : Cover n) :=
  refold t x.1 (fun d => profile hn t x.1 d (b.2-x.2)) b.1

theorem density_joint (hn : 3 ≤ n) (t : ℝ) :
    Measurable (Function.uncurry (density hn t)) := by
  change Measurable (fun z : Cover n × Cover n => ∑' k : Shift n,
    radial t (leg z.1.1 z.2.1 k) *
      (profile hn t z.1.1 (leg z.1.1 z.2.1 k) (z.2.2-z.1.2) / wrapped t z.2.1))
  refine Measurable.ennreal_tsum fun k => ?_
  have hm : Measurable (fun z : Cover n × Cover n => leg z.1.1 z.2.1 k) :=
    measurable_snd.fst.add (measurable_const.sub measurable_fst.fst)
  exact ((radial_meas _).comp hm).mul ((profile_joint hn t measurable_fst.fst hm
    (measurable_snd.snd.sub measurable_fst.snd)).div ((wrapped_meas t).comp measurable_snd.fst))

def upper (t : ℝ) (b : Coord n) := integerBound t^n * (ceiling n t / wrapped t b)

theorem upper_finite {t : ℝ} (ht : 0 < t) (b : Coord n) : upper t b < ⊤ :=
  ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
    (ENNReal.div_lt_top (ceiling_finite _ _).ne (wrapped_range ht _).1.ne')

theorem density_bound (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t) (x b : Cover n) :
    density hn t x b ≤ upper t b.1 := by
  have h : density hn t x b ≤ ∑' k : Shift n,
      radial t (leg x.1 b.1 k) * (ceiling n t / wrapped t b.1) :=
    ENNReal.tsum_le_tsum fun k => mul_le_mul_left'
      (ENNReal.div_le_div_right (profile_bound hn ht _ _ _) _) _
  have he (k) : leg x.1 b.1 k = b.1 - x.1 + shift k := by unfold leg; abel
  simp_rw [he] at h
  rw [ENNReal.tsum_mul_right] at h
  exact h.trans (mul_le_mul_right' (wrapped_bound ht (b.1-x.1)) _)

theorem density_pos (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t) (x b : Cover n) :
    0 < density hn t x b := by
  unfold density refold
  refine lt_of_lt_of_le ?_ (ENNReal.le_tsum (0 : Shift n))
  exact ENNReal.mul_pos (radial_pos _ _).ne'
    (ENNReal.div_pos (profile_pos hn ht _ _ _).ne' (wrapped_range ht _).2.ne).ne'

end Roots
end MaxwellNetwork
