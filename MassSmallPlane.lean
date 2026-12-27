import MassNormal

/-! A lower Gaussian envelope at the spatial scale of a short horizontal path. Only a first inverse determinant moment is needed. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


open Pair.Rotating Regularity

theorem det_dual_upper {M : Sym} (hm : good M) (hd : M.a + M.d = 1) (x y : ℝ) :
    quadratic (dual M) x y ≤ (x^2+y^2) * M.det⁻¹ := by
  have ha := hm.1
  have hp := hm.2.2
  have hs : 0 ≤ M.a*x^2 + 2*M.b*x*y + M.d*y^2 := by
    apply nonneg_of_mul_nonneg_right _ ha
    rw [mul_comm, show (M.a*x^2+2*M.b*x*y+M.d*y^2)*M.a =
      (M.a*x+M.b*y)^2 + M.det*y^2 by unfold Sym.det; ring]
    positivity
  have he : quadratic (dual M) x y = (M.d*x^2-2*M.b*x*y+M.a*y^2)*M.det⁻¹ := by
    simp only [quadratic,dual,div_eq_mul_inv]
    ring
  rw [he]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith [congrArg (fun u => u*(x^2+y^2)) hd]

theorem small_spatial {t : ℝ} (ht : 0 < t) {M : Sym} (hm : good M) (hd : M.a+M.d=1)
    {q : Point} (hq : ‖q‖ ≤ t) :
    ENNReal.ofReal (commonPeak t) * ENNReal.ofReal (exp (-(t*M.det⁻¹))) ≤
      Sew.spatial (2*t) M q.1 q.2 := by
  have hp := hm.2.2
  have hu := Real.sqrt_le_one.mpr (det_le hm hd)
  simp only [Prod.norm_def,Real.norm_eq_abs,max_le_iff] at hq
  have h₁ : π*(2*t)*√M.det ≤ 2*π*(2*t) := by
    nlinarith [mul_le_mul_of_nonneg_left hu (show 0 ≤ π*t by positivity),mul_pos pi_pos ht]
  unfold Sew.spatial commonPeak
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (by positivity) h₁))
    (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_))
  rw [le_div_iff₀ (by positivity : 0 < 2*t)]
  have h := (det_dual_upper hm hd q.1 q.2).trans (mul_le_mul_of_nonneg_right
    (add_le_add (sq_le_sq.mpr (hq.1.trans (le_abs_self _)))
      (sq_le_sq.mpr (hq.2.trans (le_abs_self _)))) (by positivity))
  linarith

def expense (hn : 3 ≤ n) (t : ℝ) (y d : Coord n) (w : Drivers n) :=
  ∑ i, t * (pinnedBlocks hn t y d w i).det⁻¹

def totalExpense (n : ℕ) := (n:ℝ) * (inverseBound 1 1 / (angularRate n/4))

theorem expense_int (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t) (hs : speed n t ≤ 1)
    (y d : Coord n) :
    Integrable (expense hn t y d) (batch n) ∧
    (∫ w, expense hn t y d w ∂batch n) ≤ totalExpense n := by
  have h (i : Fin n) : Integrable (fun w => (pinnedBlocks hn t y d w i).det⁻¹) (batch n) := by
    have hv := inverse_integrable (pinned (angularDriver hn i)) (pinned_law _)
      (speed_pos hn ht) (2*π*y i) (2*π*d i) 1
    unfold inverseD at hv
    simpa only [pow_one] using hv
  have hk (i : Fin n) (_ : i ∈ Finset.univ) := (h i).const_mul t
  refine ⟨integrable_finset_sum _ hk,?_⟩
  unfold expense totalExpense
  rw [integral_finset_sum _ hk]
  have hp := rate_positive hn
  refine (sum_le_sum (g := fun _ => inverseBound 1 1 / (angularRate n/4)) fun i _ => ?_).trans
    (by simp)
  rw [integral_const_mul,le_div_iff₀ (by positivity)]
  have hu := scaled_moment (pinned (angularDriver hn i)) (pinned_law _) (speed_pos hn ht) hs
    (2*π*y i) (2*π*d i) 1
  simp only [inverseD,pow_one] at hu
  rw [show t * (∫ w, (pinnedBlocks hn t y d w i).det⁻¹ ∂batch n) * (angularRate n/4) =
    speed n t / 4 * (∫ w, (pinnedBlocks hn t y d w i).det⁻¹ ∂batch n) by rw [speed_linear ht]; ring]
  exact hu

end Roots
end MaxwellNetwork
