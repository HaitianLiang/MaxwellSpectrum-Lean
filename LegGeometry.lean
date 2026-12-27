import PlaneGaussian
import GaussianMoment

/-! Positive definiteness of the random two-dimensional covariance and the precision estimate. -/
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

def angle (t a l : ℝ) (β : ℝ → ℝ) (u : ℝ) := a + l*u + √t*β u
def matrix (t a l : ℝ) (β : ℝ → ℝ) := covariance (angle t a l β)

theorem unit_trace {φ : ℝ → ℝ} (hc : Continuous φ) :
    (covariance φ).a+(covariance φ).d = 1 := by
  have h₁ : IntegrableOn (fun u => cos (φ u)^2) unitTime :=
    ((continuous_cos.comp hc).pow 2).integrableOn_Icc
  have h₂ : IntegrableOn (fun u => sin (φ u)^2) unitTime :=
    ((continuous_sin.comp hc).pow 2).integrableOn_Icc
  simp only [covariance]
  rw [← integral_add h₁ h₂]
  simp only [cos_sq_add_sin_sq,setIntegral_const,smul_eq_mul,unitTime,Real.volume_real_Icc]
  norm_num

theorem dual_lower {M : Sym} (h : good M) (tr : M.a+M.d = 1) (x y : ℝ) :
    x^2+y^2 ≤ quadratic (dual M) x y := by
  apply le_of_mul_le_mul_right _ h.2.2
  have e : quadratic (dual M) x y * M.det =
      M.d*x^2-2*M.b*x*y+M.a*y^2 := by
    have hd := h.2.2
    simp only [quadratic,dual]
    field_simp; ring
  rw [e,Sym.det]
  linarith only [sq_nonneg (M.d*x-M.b*y),sq_nonneg (M.a*y-M.b*x),
    congrArg (fun v => v*(M.d*x^2+M.a*y^2-2*M.b*x*y)) tr]

theorem sample_positive {φ : ℝ → ℝ} (hc : Continuous φ)
    (hs : sin (φ (1/2)-φ 0) ≠ 0) (x y : ℝ) (h : x ≠ 0 ∨ y ≠ 0) :
    0 < quadratic (covariance φ) x y := by
  rw [integrate_quad hc,unitTime,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hf : Continuous (sample φ x y) := by unfold sample; fun_prop
  refine intervalIntegral.integral_pos zero_lt_one hf.continuousOn (fun _ _ => sq_nonneg _) ?_
  by_cases ha : x*cos (φ 0)+y*sin (φ 0) = 0
  · refine ⟨1/2,by constructor <;> norm_num,sq_pos_of_ne_zero ?_⟩
    intro hb
    rw [sin_sub] at hs
    rcases h with hx|hy
    · apply (mul_ne_zero hx hs)
      linear_combination sin (φ (1/2))*ha - sin (φ 0)*hb
    · apply (mul_ne_zero hy hs)
      linear_combination cos (φ 0)*hb - cos (φ (1/2))*ha
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,sq_pos_of_ne_zero ha⟩

theorem covariance_good {φ : ℝ → ℝ} (hc : Continuous φ)
    (hs : sin (φ (1/2)-φ 0) ≠ 0) : good (covariance φ) := by
  let M := covariance φ
  have ha : 0 < M.a := by
    simpa [quadratic,M] using sample_positive hc hs 1 0 (Or.inl one_ne_zero)
  have hd : 0 < M.d := by
    simpa [quadratic,M] using sample_positive hc hs 0 1 (Or.inr one_ne_zero)
  refine ⟨ha,hd,?_⟩
  have he : 0 < quadratic M (-M.b) M.a := sample_positive hc hs _ _ (Or.inr ha.ne')
  change 0 < M.det
  apply pos_of_mul_pos_right _ ha.le
  unfold quadratic at he
  unfold Sym.det
  linarith only [he]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (B : PinnedGaussian μ)
theorem leg_continuous (t a l : ℝ) (ω : Ω) : Continuous (angle t a l (B.path ω)) := by
  have h := B.cont ω
  unfold angle; fun_prop

theorem half_avoid (z : ℝ) : ∀ᵐ ω ∂μ, B.path ω (1/2) ≠ z := by
  have hmap : μ.map (fun ω => B.path ω (1/2)) = gaussianReal 0 (1/4) := by
    rw [B.marginal _ (by constructor <;> norm_num)]
    congr 1
    ext; norm_num
  have hm : Measurable (fun ω => B.path ω (1/2)) := B.noise.at_time _
  have hv : μ.map (fun ω => B.path ω (1/2)) {z} = 0 := by
    rw [hmap]
    exact gaussianReal_absolutelyContinuous 0 (by norm_num : (1/4 : ℝ≥0) ≠ 0)
      (measure_singleton z)
  rw [Measure.map_apply hm (measurableSet_singleton _)] at hv
  exact ae_iff.mpr (by simpa [preimage] using hv)

theorem matrix_good {t : ℝ} (ht : 0 < t) (a l : ℝ) :
    ∀ᵐ ω ∂μ, good (matrix t a l (B.path ω)) := by
  filter_upwards [ae_all_iff.mpr (fun j : ℤ => half_avoid B ((j*π-l*(1/2))/√t))] with ω h
  apply covariance_good (leg_continuous B t a l ω)
  intro hz
  obtain ⟨j,hj⟩ := Real.sin_eq_zero_iff.mp hz
  unfold angle at hj
  rw [B.pin0] at hj
  apply h j
  rw [eq_div_iff (sqrt_pos.mpr ht).ne']
  linarith only [hj]

end Sew

end Lift
end Vision
end BridgeSpectrum

