import DiffTheta

/-! Translation on the singular Gaussian law by zero-sum vectors, proved on the unprojected independent product. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


theorem standard_density : stdLaw = (volume : Measure ℝ).withDensity (kernel1 2) := by
  apply Measure.ext_of_lintegral
  intro g hg
  have hm : Measurable (kernel1 2) := by unfold kernel1; fun_prop
  rw [lintegral_withDensity_eq_lintegral_mul _ hm hg]
  simpa using (std_integral (by norm_num : (0:ℝ) < 1) 0 hg).symm

def stdWeight (x : Coord n) := ∏ i, kernel1 2 (x i)

theorem vector_density (n : ℕ) :
    vectorLaw n = volume.withDensity (stdWeight (n := n)) := by
  haveI : SigmaFinite ((volume : Measure ℝ).withDensity (kernel1 2)) := by
    rw [← standard_density]
    infer_instance
  rw [vectorLaw,standard_density]
  exact product_density _ (fun _ : Fin n => kernel1 2) (fun _ => by unfold kernel1; fun_prop)

theorem stdWeight_meas : Measurable (stdWeight (n := n)) := by
  unfold stdWeight kernel1
  fun_prop

theorem stdWeight_formula (x : Coord n) :
    stdWeight x = (ENNReal.ofReal (√(π*2))⁻¹)^n * radial 1 x := by
  rw [radial_factor]
  simp only [stdWeight,kernel1,bump,mul_one,
    ENNReal.ofReal_mul (by positivity : 0 ≤ (√(π*2))⁻¹),
    prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]

def liftShift (t : ℝ) (r : Coord n) : Coord n := fun i => r i / √t

theorem offset_add {t : ℝ} (ht : 0 < t) {r : Coord n} (hr : ∑ i, r i = 0) (x : Coord n) :
    offset t (x + liftShift t r) = offset t x + r := by
  funext i
  have hp := (Real.sqrt_pos.mpr ht).ne'
  simp only [offset,center,liftShift,Pi.add_apply,sum_add_distrib,← sum_div,hr,zero_div,add_zero]
  rw [add_sub_right_comm,mul_add,mul_div_cancel₀ _ hp]

theorem offset_length (t : ℝ) (ht : 0 < t) (x : Coord n) :
    lengthSq (offset t x) = t * (lengthSq x - 2*((∑ i, x i)/n)*(∑ i, x i)
        + n*((∑ i, x i)/n)^2) := by
  simp only [lengthSq,offset,center,mul_pow,sq_sqrt ht.le,← mul_sum,sub_sq,
    sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  ring

theorem tilt_equation {t : ℝ} (ht : 0 < t) {r : Coord n} (hr : ∑ i, r i = 0) (x : Coord n) :
    stdWeight x * radial t (offset t x + r) =
      stdWeight (x + liftShift t r) * radial t (offset t x) := by
  rw [stdWeight_formula,stdWeight_formula,mul_assoc,mul_assoc,← offset_add ht hr]
  congr 1
  have h : (∑ i, (x + liftShift t r) i) = ∑ i, x i := by
    simp only [Pi.add_apply,liftShift,sum_add_distrib,← sum_div,hr,zero_div,add_zero]
  unfold radial
  rw [← ENNReal.ofReal_mul (exp_pos _).le,← ENNReal.ofReal_mul (exp_pos _).le,
    ← exp_add,← exp_add,offset_length _ ht,offset_length _ ht,h]
  congr 2
  field_simp
  ring

theorem angle_translate {t : ℝ} (ht : 0 < t) {r : Coord n} (hr : ∑ i, r i = 0)
    {f : Coord n → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ d, radial t (d+r) * f (d+r) ∂angleLaw n t) =
    ∫⁻ d, radial t (d-r) * f d ∂angleLaw n t := by
  have h₁ : Measurable (fun d => radial t (d+r) * f (d+r)) :=
    ((radial_meas _).mul hf).comp (measurable_id.add_const r)
  have h₂ : Measurable (fun d => radial t (d-r) * f d) :=
    ((radial_meas _).comp (measurable_id.sub_const r)).mul hf
  have h₃ := h₁.comp (offset_meas t)
  have h₄ := h₂.comp (offset_meas t)
  simp only [Function.comp_def] at h₃ h₄
  rw [angleLaw,lintegral_map h₁ (offset_meas t),lintegral_map h₂ (offset_meas t),
    vector_density,lintegral_withDensity_eq_lintegral_mul _ stdWeight_meas h₃,
    lintegral_withDensity_eq_lintegral_mul _ stdWeight_meas h₄]
  simp only [Pi.mul_apply]
  rw [← lintegral_add_right_eq_self (fun x =>
    stdWeight x * (radial t (offset t x-r) * f (offset t x))) (liftShift t r)]
  apply lintegral_congr
  intro x
  rw [offset_add ht hr,add_sub_cancel_right,← mul_assoc,← mul_assoc,tilt_equation ht hr]

end Roots
end MaxwellNetwork
