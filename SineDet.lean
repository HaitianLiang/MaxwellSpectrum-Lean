import DeterminantTail

/-! The double integral for the determinant and comparison under dyadic angle multiplication. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
open Pair.Rotating

namespace Sew
open scoped ENNReal

def turn (φ : ℝ → ℝ) (x : Point) := sin (φ x.2 - φ x.1)^2
def squareLaw := ((volume : Measure ℝ).restrict unitTime).prod
  ((volume : Measure ℝ).restrict unitTime)
instance squareProb : IsProbabilityMeasure squareLaw := by
  constructor
  rw [squareLaw,Measure.prod_apply MeasurableSet.univ]
  simp [unitTime,Real.volume_Icc]

theorem turn_cont {φ : ℝ → ℝ} (hc : Continuous φ) : Continuous (turn φ) := by
  unfold turn; fun_prop

theorem turn_int {φ : ℝ → ℝ} (hc : Continuous φ) : Integrable (turn φ) squareLaw := by
  refine (integrable_const (1:ℝ)).mono' (turn_cont hc).aestronglyMeasurable ?_
  exact Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs,turn,abs_of_nonneg (sq_nonneg _)]
    exact sin_sq_le_one _

theorem turn_formula {φ : ℝ → ℝ} (hc : Continuous φ) :
    (∫ x, turn φ x ∂squareLaw) = 2*(covariance φ).det := by
  let M := covariance φ
  have hi (s : ℝ) :
      (∫ u in unitTime, turn φ (s,u)) =
      M.a*sin (φ s)^2 + (-2*M.b)*(sin (φ s)*cos (φ s)) + M.d*cos (φ s)^2 := by
    have he (u : ℝ) : turn φ (s,u) = sample φ (-sin (φ s)) (cos (φ s)) u := by
      unfold turn sample
      rw [sin_sub]; ring
    simp_rw [he]
    rw [← integrate_quad hc]
    change quadratic M _ _ = _
    unfold quadratic; ring
  have ha : IntegrableOn (fun t => cos (φ t)^2) unitTime := ((continuous_cos.comp hc).pow 2).integrableOn_Icc
  have hb : IntegrableOn (fun t => sin (φ t)*cos (φ t)) unitTime :=
    ((continuous_sin.comp hc).mul (continuous_cos.comp hc)).integrableOn_Icc
  have hd : IntegrableOn (fun t => sin (φ t)^2) unitTime := ((continuous_sin.comp hc).pow 2).integrableOn_Icc
  have h := integral_prod (μ := (volume : Measure ℝ).restrict unitTime)
    (ν := (volume : Measure ℝ).restrict unitTime) (turn φ) (turn_int hc)
  refine h.trans ?_
  simp_rw [hi]
  have h₁ : IntegrableOn (fun x => M.a*sin (φ x)^2 + (-2*M.b)*(sin (φ x)*cos (φ x))) unitTime :=
    (hd.const_mul _).add (hb.const_mul _)
  rw [integral_add h₁ (ha.const_mul _),
    integral_add (hd.const_mul _) (hb.const_mul _),integral_const_mul,
    integral_const_mul,integral_const_mul]
  simp only [M,Sym.det,covariance]
  ring

theorem sin_dyadic (k : ℕ) (x : ℝ) : sin (2^k*x)^2 ≤ 4^k * sin x^2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' (2:ℝ) k,mul_assoc,sin_two_mul,mul_pow,pow_succ' (4:ℝ) k]
    calc
      _ ≤ (2*sin (2^k*x))^2 * 1 := by gcongr; exact cos_sq_le_one _
      _ = 4*sin (2^k*x)^2 := by ring
      _ ≤ _ := by rw [mul_assoc]; gcongr

end Sew

end Lift
end Vision
end BridgeSpectrum

