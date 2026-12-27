import LineTight

/-! A scaled Gram matrix that stays nonsingular for nonconstant short angular fluctuations. -/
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

def gram (X Y : ℝ → ℝ) : Sym :=
  ⟨∫ u in unitTime, X u^2, ∫ u in unitTime, Y u*X u, ∫ u in unitTime, Y u^2⟩

theorem gram_quad {X Y : ℝ → ℝ} (hx : Continuous X) (hy : Continuous Y) (x y : ℝ) :
    quadratic (gram X Y) x y = ∫ t in unitTime, (x*X t + y*Y t)^2 := by
  have ha : IntegrableOn (fun t => X t^2) unitTime := (hx.pow 2).integrableOn_Icc
  have hb : IntegrableOn (fun t => Y t*X t) unitTime := (hy.mul hx).integrableOn_Icc
  have hd : IntegrableOn (fun t => Y t^2) unitTime := (hy.pow 2).integrableOn_Icc
  have he : (fun t => (x*X t+y*Y t)^2) = fun t =>
      x^2 * X t^2 + (2*x*y)*(Y t*X t) + y^2*Y t^2 := by funext t; ring
  have hi : IntegrableOn (fun t => x^2 * X t^2 + (2*x*y)*(Y t*X t)) unitTime :=
    (ha.const_mul _).add (hb.const_mul _)
  rw [he,integral_add hi (hd.const_mul (y^2)),integral_add (ha.const_mul _) (hb.const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul]
  simp only [quadratic,gram]
  ring

theorem gram_good {X Y : ℝ → ℝ} (hx : Continuous X) (hy : Continuous Y)
    (hx₀ : X 0 = 1) (hy₀ : Y 0 = 0) (ht : ∃ t ∈ unitTime, Y t ≠ 0) : good (gram X Y) := by
  let M := gram X Y
  have h (x y : ℝ) (hn : x ≠ 0 ∨ y ≠ 0) : 0 < quadratic M x y := by
    rw [gram_quad hx hy,unitTime,integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one]
    have hf : Continuous (fun t => (x*X t+y*Y t)^2) := by fun_prop
    refine intervalIntegral.integral_pos zero_lt_one hf.continuousOn (fun _ _ => sq_nonneg _) ?_
    by_cases hh : x = 0
    · obtain ⟨u,hu,hv⟩ := ht
      have hne := hn.resolve_left (not_not.mpr hh)
      exact ⟨u,hu,by simpa only [hh,zero_mul,zero_add] using sq_pos_of_ne_zero (mul_ne_zero hne hv)⟩
    · exact ⟨0,⟨le_rfl,zero_le_one⟩,by simpa [hx₀,hy₀] using sq_pos_of_ne_zero hh⟩
  have ha : 0 < M.a := by simpa [quadratic] using h 1 0 (Or.inl one_ne_zero)
  have hd : 0 < M.d := by simpa [quadratic] using h 0 1 (Or.inr one_ne_zero)
  refine ⟨ha,hd,?_⟩
  change 0 < M.det
  have he := h (-M.b) M.a (Or.inr ha.ne')
  apply pos_of_mul_pos_right _ ha.le
  unfold quadratic at he
  unfold Sym.det
  linarith only [he]

def compX (D : ℝ) (φ : ℝ → ℝ) (u : ℝ) := cos (D * φ u)
def compY (i : Bool) (D : ℝ) (φ : ℝ → ℝ) (u : ℝ) :=
  (if i then (-1:ℝ) else 1) * (sinc (D * φ u) * φ u)
def shortGram (i : Bool) (D : ℝ) (φ : ℝ → ℝ) :=
  gram (compX D φ) (compY i D φ)

theorem short_good (i : Bool) {D : ℝ} {φ : ℝ → ℝ} (hc : Continuous φ) (h₀ : φ 0 = 0)
    (hn : ∃ u ∈ unitTime, φ u ≠ 0 ∧ |D*φ u| < π) :
    good (shortGram i D φ) := by
  have hx : Continuous (compX D φ) := by unfold compX; fun_prop
  have hy : Continuous (compY i D φ) := by unfold compY; fun_prop
  apply gram_good hx hy (by simp [compX,h₀]) (by simp [compY,h₀])
  obtain ⟨u,hu,hv,hw⟩ := hn
  have hm : sinc (D*φ u) ≠ 0 := by
    rcases lt_trichotomy (D*φ u) 0 with h|h|h
    · have hs := sin_pos_of_pos_of_lt_pi (neg_pos.mpr h) (by linarith [(abs_lt.mp hw).1])
      rw [sin_neg] at hs
      rw [sinc_eq h.ne]
      exact div_ne_zero (by linarith) h.ne
    · simp [h,sinc_zero]
    · rw [sinc_eq h.ne']
      exact div_ne_zero (sin_pos_of_pos_of_lt_pi h (abs_lt.mp hw).2).ne' h.ne'
  exact ⟨u,hu,mul_ne_zero (by cases i <;> simp) (mul_ne_zero hm hv)⟩

end Trial
end Lift
end Vision
end BridgeSpectrum
