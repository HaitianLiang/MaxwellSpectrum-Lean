import DeterminantTail

/-! A lower bound on the expected squared sine of a scaled increment, uniform in the angular drift. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
open Pair.Rotating

namespace Sew
open scoped ENNReal

open ProbabilityTheory
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (B : PinnedGaussian μ)

theorem gaussian_cos [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    {b : ℝ} {v : ℝ≥0} (h : μ.map f = gaussianReal b v) (x : ℝ) :
    (∫ ω, cos (x*f ω) ∂μ) ≤ exp (-(v:ℝ)*x^2/2) := by
  let e := fun y : ℝ => Complex.exp (↑(x*y) * Complex.I)
  have he : Continuous e := by unfold e; fun_prop
  have hi : Integrable (fun ω => e (f ω)) μ := by
    refine (integrable_const (1:ℝ)).mono' (he.measurable.comp hf).aestronglyMeasurable ?_
    exact Eventually.of_forall fun ω => (Complex.norm_exp_ofReal_mul_I _).le
  have hc : (∫ ω, e (f ω) ∂μ) = charFun (gaussianReal b v) x := by
    rw [← integral_map hf.aemeasurable he.aestronglyMeasurable,h,charFun_apply_real]
    simp only [e,Complex.ofReal_mul]
  have hr := integral_re hi
  change (∫ ω, (e (f ω)).re ∂μ) = (∫ ω, e (f ω) ∂μ).re at hr
  rw [hc] at hr
  simp only [e,Complex.exp_ofReal_mul_I_re] at hr
  rw [hr]
  refine (Complex.re_le_norm _).trans ?_
  rw [charFun_gaussianReal,Complex.norm_exp]
  simp [Complex.mul_re,Complex.mul_im,pow_two]
  apply le_of_eq
  ring

theorem increment_law (hB : BridgeLaw B) {u v : ℝ} (hu : u ∈ unitTime) (hv : v ∈ unitTime)
    (hle : u ≤ v) :
    ∃ w : ℝ≥0, (w:ℝ) = (v-u)*(1-(v-u)) ∧
      μ.map (fun ω => B.path ω v - B.path ω u) = gaussianReal 0 w := by
  obtain ⟨w,hw,he⟩ := hB 2 ![v,u] ![1,-1] (by
    intro i
    refine Fin.cases hv ?_ i
    intro j
    rw [show j = 0 from Subsingleton.elim _ _]
    exact hu)
  refine ⟨w,?_,?_⟩
  · simp [pinVar,Fin.sum_univ_two, min_eq_left hle,min_eq_right hle] at hw
    rw [hw]; ring
  · simpa [linearObs,Fin.sum_univ_two,sub_eq_add_neg] using he

theorem angular_increment (hB : BridgeLaw B) {u v : ℝ} (hu : u ∈ unitTime) (hv : v ∈ unitTime)
    (hle : u ≤ v) {t : ℝ} (ht : 0 < t) (a l : ℝ) :
    ∃ w : ℝ≥0, (w:ℝ) = t*((v-u)*(1-(v-u))) ∧
      μ.map (fun ω => angle t a l (B.path ω) v - angle t a l (B.path ω) u) =
        gaussianReal (l*(v-u)) w := by
  obtain ⟨w,hw,he⟩ := increment_law B hB hu hv hle
  have hm : Measurable (fun ω => B.path ω v - B.path ω u) := (B.noise.at_time _).sub (B.noise.at_time _)
  have eq : (fun ω => angle t a l (B.path ω) v - angle t a l (B.path ω) u) =
      (fun y : ℝ => l*(v-u)+y) ∘ ((fun x => √t*x) ∘ (fun ω => B.path ω v - B.path ω u)) := by
    funext ω
    simp only [Function.comp_apply,angle]; ring
  rw [eq,← Measure.map_map (by fun_prop) ((show Measurable (fun x : ℝ => √t*x) by fun_prop).comp hm),
    ← Measure.map_map (by fun_prop) hm,he,gaussianReal_map_const_mul,gaussianReal_map_const_add,
    mul_zero,zero_add]
  refine ⟨_,?_,rfl⟩
  change (√t)^2*(w:ℝ) = _
  rw [sq_sqrt ht.le,hw]


def contrast (t : ℝ) := 1/2 - exp (-t/4)/2

theorem contrast_range {t : ℝ} (ht : 0 < t) : 0 < contrast t ∧ contrast t < 1 := by
  unfold contrast
  have h := exp_lt_one_iff.mpr (show -t/4 < 0 by linarith)
  constructor <;> linarith [exp_pos (-t/4)]

theorem turn_lower [IsProbabilityMeasure μ] (hB : BridgeLaw B)
    {u v : ℝ} (hu : u ∈ Icc (0:ℝ) (1/4)) (hv : v ∈ Icc (1/2:ℝ) (3/4))
    {τ t : ℝ} (hs : 0 < τ) (a l y : ℝ) (hy : t ≤ τ*y^2) :
    contrast t ≤ ∫ ω, sin (y*(angle τ a l (B.path ω) v - angle τ a l (B.path ω) u))^2 ∂μ := by
  rcases hu with ⟨hu,hu'⟩
  rcases hv with ⟨hv,hv'⟩
  obtain ⟨w,hw,he⟩ := angular_increment B hB (u := u) (v := v)
    ⟨hu,by linarith⟩ ⟨by linarith,by linarith⟩ (by linarith) hs a l
  let f := fun ω => angle τ a l (B.path ω) v - angle τ a l (B.path ω) u
  have hm : Measurable f := by
    have hv₁ := B.noise.at_time v
    have hu₁ := B.noise.at_time u
    unfold f angle; fun_prop
  have hcos := gaussian_cos hm he (2*y)
  have hc : -(w:ℝ)*(2*y)^2/2 ≤ -t/4 := by
    have hi : 1/8 ≤ (v-u)*(1-(v-u)) := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ v-u-1/4) (by linarith : 0 ≤ 3/4-(v-u))]
    rw [hw]
    linarith only [hy,mul_le_mul_of_nonneg_left hi (show 0 ≤ τ*y^2 by positivity)]
  have hi : Integrable (fun ω => cos (2*y*f ω)) μ :=
    (integrable_const (1:ℝ)).mono'
      (Real.measurable_cos.comp (measurable_const.mul hm)).aestronglyMeasurable
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact abs_cos_le_one _)
  change contrast t ≤ ∫ ω, sin (y*f ω)^2 ∂μ
  simp_rw [sin_sq_eq_half_sub,← mul_assoc]
  rw [integral_sub (integrable_const _) (hi.div_const 2),integral_const,
    measureReal_def,measure_univ,ENNReal.toReal_one,one_smul,integral_div]
  exact sub_le_sub_left (div_le_div_of_nonneg_right
    (hcos.trans (exp_le_exp.mpr hc)) (by norm_num : (0:ℝ) ≤ 2)) _

end Sew

end Lift
end Vision
end BridgeSpectrum

