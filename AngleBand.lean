import ProfileJets

/-! A winding interval with a uniform positive probability of nondegenerate covariance, at every positive time. -/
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

open ProbabilityTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (B : PinnedGaussian μ)
theorem negative_cos [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Measurable f)
    {b : ℝ} {v : ℝ≥0} (h : μ.map f = gaussianReal b v) (x : ℝ) (hb : cos (x*b) ≤ 0) :
    (∫ ω, cos (x*f ω) ∂μ) ≤ 0 := by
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
  rw [charFun_gaussianReal,Complex.exp_re]
  refine mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le ?_
  simpa [Complex.mul_re,Complex.mul_im,pow_two,mul_comm] using hb

def band : Set Point := (Icc (0:ℝ) (1/16)) ×ˢ (Icc (5/16:ℝ) (6/16))
theorem band_meas : MeasurableSet band := measurableSet_Icc.prod measurableSet_Icc
theorem band_mass : squareLaw.real band = 1/256 := by
  have h₁ : Icc (0:ℝ) (1/16) ⊆ unitTime := Icc_subset_Icc le_rfl (by norm_num)
  have h₂ : Icc (5/16:ℝ) (6/16) ⊆ unitTime := Icc_subset_Icc (by norm_num) (by norm_num)
  rw [measureReal_def,band,squareLaw,Measure.prod_prod,
    Measure.restrict_apply measurableSet_Icc,Measure.restrict_apply measurableSet_Icc,
    inter_eq_left.mpr h₁,inter_eq_left.mpr h₂,ENNReal.toReal_mul]
  change (volume : Measure ℝ).real (Icc 0 (1/16)) * (volume : Measure ℝ).real (Icc (5/16) (6/16)) = _
  norm_num [Real.volume_real_Icc]


variable [IsProbabilityMeasure μ]

theorem band_cos {l u v : ℝ} (hl : π ≤ l) (hr : l ≤ 2*π)
    (hu : u ∈ Icc (0:ℝ) (1/16)) (hv : v ∈ Icc (5/16:ℝ) (6/16)) :
    cos (2*(l*(v-u))) ≤ 0 := by
  have hd : 1/4 ≤ v-u := by linarith [hu.2,hv.1]
  have he : v-u ≤ 3/8 := by linarith [hu.1,hv.2]
  apply Real.cos_nonpos_of_pi_div_two_le_of_le
  · linarith [mul_le_mul hl hd (by norm_num) (pi_pos.le.trans hl)]
  · linarith [mul_le_mul hr he (by linarith) (by positivity)]

theorem band_lower (hB : BridgeLaw B) {t l : ℝ} (ht : 0 < t) (a : ℝ)
    (hl : π ≤ l) (hr : l ≤ 2*π) {x : Point} (hx : x ∈ band) :
    1/2 ≤ ∫ ω, osc B t a l 1 ω x ∂μ := by
  rcases x with ⟨u,v⟩
  obtain ⟨hu,hv⟩ := hx
  change u ∈ Icc (0:ℝ) (1/16) at hu
  change v ∈ Icc (5/16:ℝ) (6/16) at hv
  obtain ⟨w,_,he⟩ := angular_increment B hB (u := u) (v := v)
    ⟨hu.1,by linarith [hu.2]⟩ ⟨by linarith [hv.1],by linarith [hv.2]⟩
    (by linarith [hu.2,hv.1]) ht a l
  let f := fun ω => angle t a l (B.path ω) v - angle t a l (B.path ω) u
  have hm : Measurable f := by
    have hv₁ := B.noise.at_time v
    have hu₁ := B.noise.at_time u
    unfold f angle; fun_prop
  have hcos := negative_cos hm he 2 (band_cos hl hr hu hv)
  have hi : Integrable (fun ω => cos (2*f ω)) μ :=
    (integrable_const (1:ℝ)).mono'
      (Real.measurable_cos.comp (measurable_const.mul hm)).aestronglyMeasurable
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact abs_cos_le_one _)
  simp only [osc,turn,one_mul]
  change 1/2 ≤ ∫ ω, sin (f ω)^2 ∂μ
  simp_rw [sin_sq_eq_half_sub]
  rw [integral_sub (integrable_const _) (hi.div_const 2),integral_const,
    measureReal_def,measure_univ,ENNReal.toReal_one,one_smul,integral_div]
  linarith

theorem band_mean (hB : BridgeLaw B) {t l : ℝ} (ht : 0 < t) (a : ℝ)
    (hl : π ≤ l) (hr : l ≤ 2*π) :
    1/512 ≤ ∫ ω, meanTurn B t a l 1 ω ∂μ := by
  have hi := osc_int B t a l 1
  unfold meanTurn
  rw [integral_integral_swap hi]
  let g := band.indicator (fun _ => (1:ℝ)/2)
  have he : (∫ x, g x ∂squareLaw) = 1/512 := by
    rw [integral_indicator band_meas,setIntegral_const,band_mass,smul_eq_mul]; norm_num
  rw [← he]
  apply integral_mono ((integrable_const _).indicator band_meas) hi.integral_prod_right
  intro x
  by_cases hx : x ∈ band
  · rw [indicator_of_mem hx]
    exact band_lower B hB ht a hl hr hx
  · rw [indicator_of_not_mem hx]
    exact integral_nonneg fun _ => sq_nonneg _

theorem band_probability (hB : BridgeLaw B) {t l : ℝ} (ht : 0 < t) (a : ℝ)
    (hl : π ≤ l) (hr : l ≤ 2*π) :
    1/1024 ≤ μ.real (smallDet B t a l (1/2048))ᶜ := by
  let D := smallDet B t a l (1/2048)
  have hD : MeasurableSet D := small_meas B _ _ _ _
  have hi := (osc_int B t a l 1).integral_prod_left
  have hg : Integrable (fun ω => (1:ℝ)/1024 + Dᶜ.indicator (fun _ => (1:ℝ)) ω) μ :=
    (integrable_const _).add ((integrable_const _).indicator hD.compl)
  have hle : ∀ ω, meanTurn B t a l 1 ω ≤ 1/1024 + Dᶜ.indicator (fun _ => (1:ℝ)) ω := by
    intro ω
    by_cases hd : ω ∈ D
    · rw [indicator_of_not_mem (show ω ∉ Dᶜ from fun h' => h' hd),add_zero]
      change (matrix t a l (B.path ω)).det ≤ 1/2048 at hd
      have he := mean_det B t a l 0 ω
      rw [pow_zero,pow_zero,one_mul] at he
      linarith
    · rw [indicator_of_mem (mem_compl hd)]
      exact (mean_le B t a l _ ω).trans (le_add_of_nonneg_left (by positivity))
  have h := (band_mean B hB ht a hl hr).trans (integral_mono hi hg hle)
  rw [integral_add (integrable_const _) ((integrable_const _).indicator hD.compl),
    integral_indicator hD.compl,setIntegral_const,integral_const,show μ.real univ = 1 by simp [measureReal_def],
    one_smul,smul_eq_mul,mul_one] at h
  change 1/1024 ≤ μ.real Dᶜ
  linarith

end Regularity

end Sew

end Lift
end Vision
end BridgeSpectrum

