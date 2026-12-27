import FlowSteps

/-! Conditional planar sampling with two independent standard normals. -/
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

def pairLaw := stdLaw.prod stdLaw
instance : IsProbabilityMeasure pairLaw := by unfold pairLaw; infer_instance

def tri (M : Sym) (w : Point) : Point :=
  (√M.a*w.1, M.b/M.a*(√M.a*w.1) + √(M.det / M.a)*w.2)

theorem factor_plane {t : ℝ} (ht : 0 < t) {M : Sym} (hm : good M) (x y : ℝ) :
    spatial (2*t) M x y =
      kernel1 (2*(t*M.a)) (x-0) * kernel1 (2*(t*(M.det/M.a))) (y-M.b/M.a*x) := by
  have ha := hm.1
  have hd := hm.2.2
  have e : -quadratic (dual M) x y/(2*t) =
      -(x^2)/(2*(t*M.a)) + -((y-M.b/M.a*x)^2)/(2*(t*(M.det/M.a))) := by
    simp only [quadratic,dual]
    field_simp
    unfold Sym.det
    ring
  have hc : √(π*(2*(t*M.a)))*√(π*(2*(t*(M.det/M.a)))) = π*(2*t)*√M.det := by
    rw [← Real.sqrt_mul (by positivity),show π*(2*(t*M.a))*(π*(2*(t*(M.det/M.a)))) =
        (π*(2*t))^2*M.det by field_simp; ring,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]
  unfold spatial kernel1
  rw [sub_zero,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    mul_mul_mul_comm (√(π*(2*(t*M.a))))⁻¹,← exp_add,← mul_inv,hc,e,one_div]

theorem planar_tri {t : ℝ} (ht : 0 < t) {M : Sym} (hm : good M)
    {g : Point → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ q, g q ∂planar (2*t) M) = ∫⁻ w, g (√t • tri M w) ∂pairLaw := by
  have ha := hm.1
  have hd := hm.2.2
  let f := fun x y : ℝ => kernel1 (2*(t*(M.det/M.a))) (y-M.b/M.a*x)*g (x,y)
  have hf : Measurable (Function.uncurry f) := by
    unfold Function.uncurry f
    apply Measurable.mul
    · exact (kernel1_measurable _).comp (show Measurable (fun z : Point => z.2-M.b/M.a*z.1) by fun_prop)
    · exact hg
  have h (x : ℝ) : Measurable (f x) := by
    unfold f
    apply Measurable.mul
    · unfold kernel1; fun_prop
    · exact hg.comp (show Measurable (fun y : ℝ => (x,y)) by fun_prop)
  have h₀ : Measurable (fun w => g (√t • tri M w)) := hg.comp (show Measurable (fun w => √t • tri M w) by unfold tri; fun_prop)
  have h₁ : Measurable (fun q : Point => spatial (2*t) M q.1 q.2 * g q) :=
    (show Measurable (fun q : Point => spatial (2*t) M q.1 q.2) by
      unfold spatial quadratic; fun_prop).mul hg
  rw [planar_test _ _ hg]
  refine (lintegral_prod (μ := (volume : Measure ℝ)) (ν := volume) _ h₁.aemeasurable).trans ?_
  refine Eq.trans ?_ (lintegral_prod (μ := stdLaw) (ν := stdLaw) _ h₀.aemeasurable).symm
  simp only [factor_plane ht hm,mul_assoc]
  change (∫⁻ x, ∫⁻ y, kernel1 (2*(t*M.a)) (x-0)*f x y) = _
  simp_rw [lintegral_const_mul _ (h _)]
  rw [std_integral (mul_pos ht ha) 0 (g := fun x => ∫⁻ y, f x y) hf.lintegral_prod_right']
  apply lintegral_congr
  intro u
  unfold f
  rw [std_integral (mul_pos ht (div_pos hd ha)) _ (g := fun y => g (0 + √(t*M.a)*u,y))
    (hg.comp (show Measurable (fun y : ℝ => (0 + √(t*M.a)*u,y)) by fun_prop))]
  apply lintegral_congr
  intro v
  congr 1
  ext <;> simp only [tri,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Real.sqrt_mul ht.le] <;> ring

end Regularity
end Sew
end Lift
end Vision
end BridgeSpectrum
