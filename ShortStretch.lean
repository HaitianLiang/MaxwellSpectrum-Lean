import ShortGram

/-! Exact covariance rescaling in coordinates parallel and transverse to the limiting short direction. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
namespace Trial
open Pair
open Sew Sew.Regularity
open scoped ENNReal

open Pair.Rotating

def axisBase (i : Bool) := if i then π/2 else (0:ℝ)
def adapt (i : Bool) (x y : ℝ) : Point := if i then (y,x) else (x,y)
def stretch (i : Bool) (D : ℝ) (M : Sym) : Sym :=
  if i then ⟨D^2*M.d,D*M.b,M.a⟩ else ⟨M.a,D*M.b,D^2*M.d⟩

theorem compY_mul (i : Bool) (D : ℝ) (φ : ℝ → ℝ) (u : ℝ) :
    D * compY i D φ u = (if i then (-1:ℝ) else 1) * sin (D*φ u) := by
  have h (x : ℝ) : sinc x * x = sin x := by
    by_cases hx : x = 0
    · simp [hx]
    · rw [sinc_eq hx,div_mul_cancel₀ _ hx]
  rw [← h,compY]
  ring

theorem stretch_cov (i : Bool) (D : ℝ) (φ : ℝ → ℝ) :
    covariance (fun u => axisBase i+D*φ u) = stretch i D (shortGram i D φ) := by
  let X := compX D φ
  let Y := compY i D φ
  have hc (u : ℝ) : cos (axisBase i+D*φ u) = if i then D*Y u else X u := by
    unfold Y X
    cases i <;> simp [axisBase,compY_mul,compX,cos_add]
  have hs (u : ℝ) : sin (axisBase i+D*φ u) = if i then X u else D*Y u := by
    unfold Y X
    cases i <;> simp [axisBase,compY_mul,compX,sin_add]
  have h₁ : (∫ u in unitTime, (D*Y u)^2) = D^2*(∫ u in unitTime, Y u^2) := by
    simp_rw [mul_pow,integral_const_mul]
  have h₂ : (∫ u in unitTime, X u*(D*Y u)) = D*(∫ u in unitTime, Y u*X u) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with u
    ring
  have h₃ : (∫ u in unitTime, D*Y u*X u) = D*(∫ u in unitTime, Y u*X u) := by
    simp_rw [mul_assoc,integral_const_mul]
  unfold covariance
  simp_rw [hc,hs]
  change _ = stretch i D (gram X Y)
  cases i <;> simp only [Bool.false_eq_true,if_false,if_true,h₁,h₂,h₃,stretch,gram]

theorem stretch_det (i : Bool) (D : ℝ) (M : Sym) : (stretch i D M).det = D^2*M.det := by
  cases i <;> simp [stretch,Sym.det] <;> ring

theorem stretch_quad (i : Bool) {D : ℝ} (hd : 0 < D) (M : Sym) (x y : ℝ) :
    quadratic (dual (stretch i D M)) (adapt i x (D*y)).1 (adapt i x (D*y)).2 =
    quadratic (dual M) x y := by
  by_cases h : M.det = 0
  · simp [quadratic,dual,stretch_det,h]
  unfold quadratic dual
  rw [stretch_det]
  cases i <;> simp only [stretch,adapt,Bool.false_eq_true,if_false,if_true] <;>
    field_simp <;> ring

theorem stretch_spatial (i : Bool) {D : ℝ} (hd : 0 < D) (M : Sym) (x y : ℝ) :
    ENNReal.ofReal D * spatial 1 (stretch i D M) (adapt i x (D*y)).1 (adapt i x (D*y)).2 =
      spatial 1 M x y := by
  rw [spatial,stretch_quad i hd,stretch_det,sqrt_mul (sq_nonneg D),Real.sqrt_sq hd.le,
    ← mul_assoc,← ENNReal.ofReal_mul hd.le,spatial]
  rw [show D*(1/(π*1*(D*√M.det))) = 1/(π*1*√M.det) by
    rw [show π*1*(D*√M.det) = D*(π*1*√M.det) by ring,one_div,mul_inv,
      ← mul_assoc,mul_inv_cancel₀ hd.ne',one_mul,one_div]]

theorem unit_spatial {T : ℝ} (ht : 0 < T) (M : Sym) (x y : ℝ) :
    ENNReal.ofReal T * spatial T M (√T*x) (√T*y) = spatial 1 M x y := by
  have he : quadratic (dual M) (√T*x) (√T*y) = T*quadratic (dual M) x y := by
    unfold quadratic
    rw [← sq_sqrt ht.le]
    simp only [sqrt_sq (sqrt_nonneg _)]
    ring
  rw [spatial,he,neg_div,mul_div_cancel_left₀ _ ht.ne',← mul_assoc,← ENNReal.ofReal_mul ht.le,
    spatial,div_one]
  rw [show T*(1/(π*T*√M.det)) = 1/(π*1*√M.det) by
    rw [show π*T*√M.det = T*(π*1*√M.det) by ring,one_div,mul_inv,
      ← mul_assoc,mul_inv_cancel₀ ht.ne',one_mul,one_div]]

end Trial
end Lift
end Vision
end BridgeSpectrum
