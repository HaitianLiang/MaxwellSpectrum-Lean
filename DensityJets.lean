import PolynomialJets

/-! Global polynomial growth after extracting the angular Gaussian. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
open Pair.Rotating

namespace Sew
open scoped ENNReal

namespace Regularity
open Metric

theorem inv_poly (t a : ℝ) : Poly t a (fun β n z => (cov t a β n z).det⁻¹) := by
  have h := cost_nn
  refine ⟨2*(1+detCost)^2,by positivity,3,fun β hb n z =>
    ((det_jet t a hb.1 n z).inv (hb.det n) (hb.top n z)).mono ?_⟩
  rw [mul_right_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (zero_le_one.trans (hb.one n z)) (radius_ge hb n z).2.2.2 3) (by positivity)

theorem sqrt_poly (t a : ℝ) : Poly t a (fun β n z => √(cov t a β n z).det⁻¹) := by
  obtain ⟨C,hC,m,h⟩ := inv_poly t a
  refine ⟨C*(1+C)^2,by positivity,m+m*2,fun β hb n z => ((h β hb n z).sqrt (hb.one n)).mono ?_⟩
  let R := radius t a β n z
  have hr : 1 ≤ R := (radius_ge hb n z).1
  have hn := zero_le_one.trans hr
  have e : 1+C*R^m ≤ (1+C)*R^m := by
    rw [add_mul,one_mul]; exact add_le_add (one_le_pow₀ hr) le_rfl
  calc
    _ ≤ C*R^m*((1+C)*R^m)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) e _) (by change 0 ≤ C*R^m; positivity)
    _ = _ := by unfold R; rw [pow_add,pow_mul]; ring

theorem quad_poly (t a : ℝ) :
    Poly t a (fun β n z => quadratic (dual (cov t a β n z)) z.1 z.2.1) := by
  have he : 0 ≤ entryCost := by unfold entryCost trigCost; positivity
  have ha : Poly t a (fun β n z => (cov t a β n z).a) :=
    Poly.bounded he fun β h n z => (entries t a h.1 n z).1
  have hb : Poly t a (fun β n z => (cov t a β n z).b) :=
    Poly.bounded he fun β h n z => (entries t a h.1 n z).2.1
  have hd : Poly t a (fun β n z => (cov t a β n z).d) :=
    Poly.bounded he fun β h n z => (entries t a h.1 n z).2.2
  have hx : Poly t a (fun _ _ z => z.1) := Poly.coord t a xL
  have hy : Poly t a (fun _ _ z => z.2.1) := Poly.coord t a yL
  have hi := inv_poly t a
  simp only [quadratic,dual,div_eq_mul_inv]
  exact (((hd.mul hi).mul hx.sq).add ((((Poly.const t a 2).mul (hb.neg.mul hi)).mul hx).mul hy)).add
    ((ha.mul hi).mul hy.sq)

def gauss (t a : ℝ) (n : ℤ) (z : Pose) := exp (-(inc a n z)^2/(2*t))

def density (t a : ℝ) (β : ℝ → ℝ) (n : ℤ) (z : Pose) :=
  ((√(π*(2*t)))⁻¹ * (1/(π*(2*t)*√(cov t a β n z).det)) *
    exp (-quadratic (dual (cov t a β n z)) z.1 z.2.1 / (2*t))) * gauss t a n z

theorem density_poly {t : ℝ} (ht : 0 < t) (a : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ m : ℕ, ∀ β, Valid t a β → ∀ n z,
      Jet (density t a β n) z (C * radius t a β n z ^ m * gauss t a n z) := by
  have hg : Poly t a (fun _ n z => -(inc a n z)^2/(2*t)) :=
    (Poly.inc t a).sq.neg.mul (Poly.const t a (2*t)⁻¹)
  have hq : Poly t a (fun β n z => -quadratic (dual (cov t a β n z)) z.1 z.2.1 / (2*t)) :=
    (quad_poly t a).neg.mul (Poly.const t a (2*t)⁻¹)
  have hp := hq.exp (by
    intro β h n z
    have hq' : 0 ≤ quadratic (dual (cov t a β n z)) z.1 z.2.1 :=
      le_trans (by positivity) (dual_lower (h.2 (inc a n z)) (h.trace n z) z.1 z.2.1)
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq') (by positivity))
  have hs : Poly t a (fun β n z => 1/(π*(2*t)*√(cov t a β n z).det)) := by
    simp only [one_div,mul_inv]
    simpa only [Real.sqrt_inv,mul_inv] using
      (Poly.const t a (π*(2*t))⁻¹).mul (sqrt_poly t a)
  exact (((Poly.const t a (√(π*(2*t)))⁻¹).mul hs).mul hp).damped hg

end Regularity

end Sew

end Lift
end Vision
end BridgeSpectrum

