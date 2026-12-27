import ArcCouple

/-! A two-test-function form of the square-root density comparison. It is stable under integration and finite products. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


def ArcAff (x y z : ℝ≥0∞) (K : ℝ) :=
  ∀ a b : ℝ, ENNReal.ofReal (2*|a*b|)*x ≤
    ENNReal.ofReal (a^2)*y+ENNReal.ofReal (b^2)*z+ENNReal.ofReal (2*|a*b| *K)*x

def ArcRoot (x y z : ℝ≥0∞) (K : ℝ) := (1-K)*x.toReal ≤ √y.toReal*√z.toReal

theorem arc_aff_test {x y z : ℝ≥0∞} {K : ℝ} (hx : x ≠ ⊤) (hy : y ≠ ⊤) (hz : z ≠ ⊤)
    (hk : 0 ≤ K) :
    ArcAff x y z K ↔ ∀ a b : ℝ, 2*|a*b| *((1-K)*x.toReal) ≤ a^2*y.toReal+b^2*z.toReal := by
  unfold ArcAff
  apply forall_congr'; intro a; apply forall_congr'; intro b
  have h (v : ℝ) (w : ℝ≥0∞) (hw : w ≠ ⊤) : ENNReal.ofReal v*w ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hw
  rw [← ENNReal.toReal_le_toReal (h _ _ hx)
    (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨h _ _ hy,h _ _ hz⟩,h _ _ hx⟩),
    ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨h _ _ hy,h _ _ hz⟩) (h _ _ hx),
    ENNReal.toReal_add (h _ _ hy) (h _ _ hz)]
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (show 0 ≤ 2*|a*b| by positivity),
    ENNReal.toReal_ofReal (sq_nonneg _),ENNReal.toReal_ofReal (show 0 ≤ 2*|a*b| *K by positivity)]
  constructor <;> intro H <;> linarith only [H]

theorem ArcRoot.aff {x y z : ℝ≥0∞} {K : ℝ} (h : ArcRoot x y z K)
    (hx : x ≠ ⊤) (hy : y ≠ ⊤) (hz : z ≠ ⊤) (hk : 0 ≤ K) : ArcAff x y z K := by
  rw [arc_aff_test hx hy hz hk]
  intro a b
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*|a*b|)).trans ?_
  rw [abs_mul]
  have hh := sq_nonneg (|a| *√y.toReal-|b| *√z.toReal)
  rw [sub_sq,mul_pow,mul_pow,sq_abs,sq_abs,sq_sqrt ENNReal.toReal_nonneg,
    sq_sqrt ENNReal.toReal_nonneg] at hh
  linarith only [hh]

theorem ArcAff.root {x y z : ℝ≥0∞} {K : ℝ} (h : ArcAff x y z K)
    (hx : x ≠ ⊤) (hy : y ≠ ⊤) (hz : z ≠ ⊤) (hy' : 0 < y) (hz' : 0 < z)
    (hk : 0 ≤ K) : ArcRoot x y z K := by
  have hh := (arc_aff_test hx hy hz hk).mp h (√z.toReal) (√y.toReal)
  have hb : 0 < 2*(√z.toReal*√y.toReal) := by
    have := ENNReal.toReal_pos hy'.ne' hy
    have := ENNReal.toReal_pos hz'.ne' hz
    positivity
  rw [abs_of_nonneg (by positivity),sq_sqrt ENNReal.toReal_nonneg,sq_sqrt ENNReal.toReal_nonneg] at hh
  apply le_of_mul_le_mul_left _ hb
  refine hh.trans (le_of_eq ?_)
  rw [show 2 * (√z.toReal*√y.toReal)*(√y.toReal*√z.toReal) =
    2*(√z.toReal)^2*(√y.toReal)^2 by ring,sq_sqrt ENNReal.toReal_nonneg,sq_sqrt ENNReal.toReal_nonneg]
  ring

theorem arc_weight_aff {x y z : ℝ≥0∞} {K : ℝ} (hx : x ≠ ⊤) (hy : y ≠ ⊤) (hz : z ≠ ⊤)
    (hk : 0 ≤ K) (h : K ≤ 1 → ArcWeight x y z K) : ArcAff x y z K := by
  refine ArcRoot.aff ?_ hx hy hz hk
  unfold ArcRoot
  by_cases hs : K ≤ 1
  · have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top hy hz) (h hs)
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (exp_pos _).le,ENNReal.toReal_pow,ENNReal.toReal_mul] at hh
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,sq_sqrt ENNReal.toReal_nonneg,sq_sqrt ENNReal.toReal_nonneg]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) hh
    nlinarith [Real.add_one_le_exp (-K)]
  exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) ENNReal.toReal_nonneg).trans (by positivity)

theorem ArcRoot.mul {x y z X Y Z : ℝ≥0∞} {K H : ℝ}
    (h : ArcRoot x y z K) (h' : ArcRoot X Y Z H) (hk : 0 ≤ K) (hh : 0 ≤ H) :
    ArcRoot (x*X) (y*Y) (z*Z) (K+H) := by
  unfold ArcRoot at *
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_mul,sqrt_mul ENNReal.toReal_nonneg,
    sqrt_mul ENNReal.toReal_nonneg,mul_mul_mul_comm (√y.toReal)]
  by_cases ha : K+H ≤ 1
  · refine le_trans ?_ (mul_le_mul h h' (mul_nonneg (by linarith) ENNReal.toReal_nonneg) (by positivity))
    rw [mul_mul_mul_comm (1-K)]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)).trans (by positivity)

end Roots
end MaxwellNetwork
