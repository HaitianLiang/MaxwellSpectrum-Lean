import ItoGaussian

/-! Uniqueness of the conditional planar law from all its real projections. -/
noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal
namespace BridgeSpectrum
namespace Vision
namespace Lift
namespace Sew
namespace SpatialIto

open Pair.Rotating Regularity

def proj (u v : ℝ) (q : Point) := u*q.1 + v*q.2

def dot : Point →ₗ[ℝ] Point →ₗ[ℝ] ℝ where
  toFun q :=
    { toFun := fun p => proj p.1 p.2 q
      map_add' := by intro p r; simp [proj]; ring
      map_smul' := by intro c p; simp [proj]; ring }
  map_add' := by intro p r; apply LinearMap.ext; intro q; simp [proj]; ring
  map_smul' := by intro c p; apply LinearMap.ext; intro q; simp [proj]; ring

theorem proj_ext {m n : Measure Point} [IsFiniteMeasure m] [IsFiniteMeasure n]
    (h : ∀ u v : ℝ, m.map (proj u v) = n.map (proj u v)) : m = n := by
  have hs (q : Point) (hq : q ≠ 0) : dot q ≠ 0 := by
    intro he
    apply hq
    have h1 : proj 1 0 q = 0 := LinearMap.congr_fun he (1,0)
    have h2 : proj 0 1 q = 0 := LinearMap.congr_fun he (0,1)
    exact Prod.ext (by simpa [proj] using h1) (by simpa [proj] using h2)
  have hc : Continuous (fun z : Point × Point => dot z.1 z.2) := by
    change Continuous (fun z : Point × Point => proj z.2.1 z.2.2 z.1)
    unfold proj; fun_prop
  refine MeasureTheory.ext_of_integral_char_eq (V := Point) (W := Point) (e := Real.probChar)
    (L := dot) Real.continuous_probChar Real.probChar_ne_one hs hc ?_
  intro p
  let e := fun x : ℝ => (probChar x : ℂ)
  have he : Continuous e := continuous_subtype_val.comp continuous_probChar
  have hm : Measurable (proj p.1 p.2) := by unfold proj; fun_prop
  change (∫ q, e (proj p.1 p.2 q) ∂m) = ∫ q, e (proj p.1 p.2 q) ∂n
  rw [← integral_map hm.aemeasurable he.aestronglyMeasurable,
    ← integral_map hm.aemeasurable he.aestronglyMeasurable,h]

def factor (t : ℝ) (M : Sym) (w : Point) := √t • tri M w

theorem factor_meas (t : ℝ) (M : Sym) : Measurable (factor t M) := by
  unfold factor tri; fun_prop

theorem factor_law {t : ℝ} (ht : 0 < t) {M : Sym} (hm : good M) :
    pairLaw.map (factor t M) = planar (2*t) M := by
  ext S hS
  have h := planar_tri ht hm (g := S.indicator (fun _ => 1))
    (measurable_const.indicator hS)
  erw [← lintegral_map ((measurable_const (a := (1:ℝ≥0∞))).indicator hS) (factor_meas t M)] at h
  simpa [lintegral_indicator hS] using h.symm

theorem factor_gauss {t : ℝ} (ht : 0 < t) {M : Sym} (hm : good M) (u v : ℝ) :
    ∃ b : ℝ≥0, (b:ℝ) = t * quadratic M u v ∧
      (planar (2*t) M).map (proj u v) = gaussianReal 0 b := by
  let c := √t * √M.a * (u + v * (M.b / M.a))
  let d := √t * √(M.det / M.a) * v
  have hc := gaussianReal_map_const_mul (μ := 0) (v := 1) c
  have hd := gaussianReal_map_const_mul (μ := 0) (v := 1) d
  rw [mul_zero,mul_one] at hc hd
  have he := sum_normal (f := fun x => c*x) (g := fun x => d*x)
    (by fun_prop) (by fun_prop) hc hd
  refine ⟨_,?_,Eq.trans ?_ he⟩
  · have ha := hm.1
    have hx := hm.2.2
    change c^2 + d^2 = _
    simp only [c,d,mul_pow,Real.sq_sqrt ht.le,Real.sq_sqrt ha.le,
      Real.sq_sqrt (show 0 ≤ M.det/M.a by positivity),quadratic]
    unfold Sym.det
    field_simp
    ring
  · rw [← factor_law ht hm,Measure.map_map (by unfold proj; fun_prop) (factor_meas t M)]
    congr 1
    funext w
    simp only [Function.comp_apply,proj,factor,tri,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,c,d]
    ring

end SpatialIto
end Sew
end Lift
end Vision
end BridgeSpectrum
