import Adjoint
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Covariance of the spatial endpoint conditional on a lifted angular path.
A lower bound is obtained from averaged, rather than supremum, endpoint errors. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
open Pair.Rotating

abbrev unitTime := Icc (0:ℝ) 1
def covariance (φ : ℝ → ℝ) : Sym :=
  ⟨∫ t in unitTime, cos (φ t)^2, ∫ t in unitTime, sin (φ t)*cos (φ t),
    ∫ t in unitTime, sin (φ t)^2⟩

def score (φ : ℝ → ℝ) := 1 / (2*π*√(covariance φ).det)
def quadratic (M : Sym) (x y : ℝ) := M.a*x^2 + 2*M.b*x*y + M.d*y^2
def sample (φ : ℝ → ℝ) (x y t : ℝ) := (x*cos (φ t) + y*sin (φ t))^2

theorem integrate_quad {φ : ℝ → ℝ} (hc : Continuous φ) (x y : ℝ) :
    quadratic (covariance φ) x y = ∫ t in unitTime, sample φ x y t := by
  have ha : IntegrableOn (fun t => cos (φ t)^2) unitTime := ((Real.continuous_cos.comp hc).pow 2).integrableOn_Icc
  have hb : IntegrableOn (fun t => sin (φ t)*cos (φ t)) unitTime :=
    ((Real.continuous_sin.comp hc).mul (Real.continuous_cos.comp hc)).integrableOn_Icc
  have hd : IntegrableOn (fun t => sin (φ t)^2) unitTime := ((Real.continuous_sin.comp hc).pow 2).integrableOn_Icc
  have he : sample φ x y = fun t =>
      x^2 * cos (φ t)^2 + (2*x*y)*(sin (φ t)*cos (φ t)) + y^2*sin (φ t)^2 := by
    funext t; unfold sample; ring
  have hi : IntegrableOn (fun t => x^2 * cos (φ t)^2 + (2*x*y)*(sin (φ t)*cos (φ t))) unitTime :=
    (ha.const_mul _).add (hb.const_mul _)
  rw [he,integral_add hi (hd.const_mul (y^2)),
    integral_add (ha.const_mul _) (hb.const_mul _),integral_const_mul,
    integral_const_mul,integral_const_mul]
  simp only [quadratic,covariance]
  ring

theorem branch_covariance {d : ℝ} (hd : d ≠ 0) : covariance (fun t => d*t) = arc 0 d := by
  obtain ⟨ha,hb,hc⟩ := arc_integrals 0 hd
  have h (f : ℝ → ℝ) : (∫ t in unitTime, f (d*t)) = (∫ t in (0:ℝ)..0+d, f t) / d := by
    rw [unitTime,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_mul_left f hd,mul_zero,mul_one,zero_add,smul_eq_mul,div_eq_inv_mul]
  have ex {M N : Sym} (a : M.a=N.a) (b : M.b=N.b) (d : M.d=N.d) : M=N := by
    cases M; cases N; simp_all
  apply ex
  · exact (h (fun t => cos t ^ 2)).trans ha.symm
  · exact (h (fun t => sin t * cos t)).trans hb.symm
  · exact (h (fun t => sin t ^ 2)).trans hc.symm

theorem determinant {M : Sym} {r : ℝ} (hr : 0 < r)
    (h : ∀ x y, r*(x^2+y^2) ≤ quadratic M x y) : r^2 ≤ M.det := by
  have ha : r ≤ M.a := by simpa [quadratic] using h 1 0
  have hp := hr.trans_le ha
  have hz := h (-M.b) M.a
  unfold quadratic at hz
  have h₁ : r*M.a^2 ≤ M.a*M.det := by
    unfold Sym.det
    linarith only [hz,mul_nonneg hr.le (sq_nonneg M.b)]
  apply le_of_mul_le_mul_left _ hp
  linarith only [h₁,mul_le_mul_of_nonneg_left ha (mul_pos hr hp).le]

theorem first_component (x y a : ℝ) :
    x^2/2 - (x^2+y^2)*sin a^2 ≤ (x*cos a + y*sin a)^2 := by
  have he := congrArg (fun r : ℝ => x^2*r) (Real.sin_sq_add_cos_sq a)
  dsimp only at he
  linarith only [he,sq_nonneg (x*cos a+2*y*sin a),sq_nonneg (x*sin a)]

theorem last_component (x y a : ℝ) :
    y^2/2 - (x^2+y^2)*cos a^2 ≤ (x*cos a + y*sin a)^2 := by
  have he := congrArg (fun r : ℝ => y^2*r) (Real.sin_sq_add_cos_sq a)
  dsimp only at he
  linarith only [he,sq_nonneg (2*x*cos a+y*sin a),sq_nonneg (y*cos a)]

theorem partial_quad {φ : ℝ → ℝ} (hc : Continuous φ) (x y : ℝ)
    {u v : ℝ} (hu : 0 ≤ u) (hv : v ≤ 1) :
    (∫ t in Icc u v, sample φ x y t) ≤ quadratic (covariance φ) x y := by
  rw [integrate_quad hc]
  have hf : Continuous (sample φ x y) := by unfold sample; fun_prop
  exact setIntegral_mono_set hf.integrableOn_Icc
    (Eventually.of_forall fun _ => sq_nonneg _)
    (Eventually.of_forall fun _ ht => ⟨hu.trans ht.1,ht.2.trans hv⟩)

theorem covariance_lower {φ : ℝ → ℝ} (hc : Continuous φ) {h : ℝ}
    (hh : 0 < h) (hh' : h ≤ 1)
    (ha : (∫ t in Icc 0 h, sin (φ t)^2) ≤ h/8)
    (hb : (∫ t in Icc (1-h) 1, cos (φ t)^2) ≤ h/8) :
    (h/8)^2 ≤ (covariance φ).det := by
  apply determinant (by positivity)
  intro x y
  have hf : Continuous (sample φ x y) := by unfold sample; fun_prop
  have H {a b r : ℝ} {g : ℝ → ℝ} (h₀ : 0 ≤ a) (h₁ : b ≤ 1) (hl : b-a = h)
      (hg : Continuous g) (he : (∫ t in Icc a b, g t) ≤ h/8)
      (hp : ∀ t, r^2/2 - (x^2+y^2)*g t ≤ sample φ x y t) :
      h*(r^2/2) - (x^2+y^2)*(h/8) ≤ quadratic (covariance φ) x y := by
    have hz := setIntegral_mono_on (μ := (volume : Measure ℝ))
      (((continuous_const (y := r^2/2)).sub ((continuous_const (y := x^2+y^2)).mul hg)).integrableOn_Icc)
      hf.integrableOn_Icc measurableSet_Icc (fun t _ => hp t)
      (s := Icc a b)
    rw [integral_sub (continuous_const (y := r^2/2)).integrableOn_Icc
      (hg.integrableOn_Icc.const_mul _),integral_const_mul,setIntegral_const,
      Real.volume_real_Icc,hl,max_eq_left hh.le,smul_eq_mul] at hz
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ x^2+y^2)) _).trans
      (hz.trans (partial_quad hc x y h₀ h₁))
  have h₁ := H le_rfl hh' (sub_zero _) ((Real.continuous_sin.comp hc).pow 2) ha (fun t => first_component x y (φ t))
  have h₂ := H (sub_nonneg.mpr hh') le_rfl (by ring) ((Real.continuous_cos.comp hc).pow 2) hb
    (fun t => last_component x y (φ t))
  linarith only [h₁,h₂]

end Lift
end Vision
end BridgeSpectrum
