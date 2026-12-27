import SewCovariance
import AngularMass

/-! The angular Gaussian product as a translated normal law with variance T/4. -/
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
def kernel1 (T x : ℝ) := ENNReal.ofReal ((√(π*T))⁻¹ * exp (-(x^2)/T))
def prefactor (T l : ℝ) := ENNReal.ofReal (gaussian T l/√(2*π*T))
def quarter (T : ℝ) := (⟨(√T)^2,sq_nonneg _⟩ : ℝ≥0)*(1/4)

theorem center_map (T l : ℝ) :
    midLaw.map (center T l) = gaussianReal (l/2) (quarter T) := by
  have he : center T l = (fun y : ℝ => l/2+y) ∘ (fun x => √T*x) := rfl
  rw [he,← Measure.map_map (by fun_prop) (by fun_prop),midLaw,
    gaussianReal_map_const_mul,gaussianReal_map_const_add,mul_zero,zero_add]
  rfl

theorem quarter_eq {T : ℝ} (ht : 0 < T) : (quarter T : ℝ) = T/4 := by
  simp only [quarter,NNReal.coe_mul,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
  change (√T)^2*(1/4) = T/4
  rw [sq_sqrt ht.le]; ring

theorem product_angular {T : ℝ} (ht : 0 < T) (l x : ℝ) :
    kernel1 T x * kernel1 T (x-l) = prefactor T l * gaussianPDF (l/2) (quarter T) x := by
  unfold kernel1 prefactor gaussianPDF gaussianPDFReal gaussian
  change _ = ENNReal.ofReal (exp (-(l^2)/(2*T))/√(2*π*T)) *
    ENNReal.ofReal ((√(2*π*(quarter T : ℝ)))⁻¹ * exp (-(x-l/2)^2/(2*(quarter T : ℝ))))
  rw [quarter_eq ht,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [div_eq_inv_mul (exp _),mul_mul_mul_comm,mul_mul_mul_comm (√(2*π*T))⁻¹ (exp _),
    ← exp_add,← exp_add,← mul_inv,← mul_inv,mul_self_sqrt (by positivity),
    ← sqrt_mul (by positivity),show 2*π*T*(2*π*(T/4)) = (π*T)^2 by ring,
    Real.sqrt_sq (by positivity)]
  congr 2
  field_simp; ring

theorem normal_integral {T : ℝ} (ht : 0 < T) (l : ℝ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ x, kernel1 T x * kernel1 T (x-l) * g x) =
      prefactor T l * ∫⁻ v, g (center T l v) ∂midLaw := by
  have hq : quarter T ≠ 0 := by
    intro h
    have he := quarter_eq ht
    rw [h] at he
    change (0:ℝ) = T/4 at he
    linarith
  have hc : Measurable (center T l) := by unfold center; fun_prop
  rw [← lintegral_map hg hc,center_map,gaussianReal_of_var_ne_zero _ hq,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hg]
  simp only [Pi.mul_apply]
  rw [← lintegral_const_mul _ ((measurable_gaussianPDF _ _).mul hg)]
  apply lintegral_congr
  intro x
  rw [product_angular ht,mul_assoc]

theorem unfold_period (g : ℝ → ℝ≥0∞) :
    (∑' n : ℤ, ∫⁻ x in Ico 0 π, g (x+n*π)) = ∫⁻ x, g x := by
  have h (n : ℤ) :
      (∫⁻ x in Ico 0 π, g (x+n*π)) = ∫⁻ x in Ico (n • π) ((n+1) • π), g x := by
    rw [← lintegral_indicator measurableSet_Ico,← lintegral_indicator measurableSet_Ico,
      ← lintegral_add_right_eq_self (μ := (volume : Measure ℝ))
        ((Ico (n • π) ((n+1) • π)).indicator g) (n*π)]
    apply lintegral_congr
    intro x
    have hi : x+n*π ∈ Ico (n • π) ((n+1) • π) ↔ x ∈ Ico 0 π := by
      simp only [zsmul_eq_mul,Int.cast_add,Int.cast_one,mem_Ico]
      constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
    simp only [indicator,hi]
  simp_rw [h]
  rw [← lintegral_iUnion (fun _ => measurableSet_Ico) (pairwise_disjoint_Ico_zsmul π),
    iUnion_Ico_zsmul pi_pos,setLIntegral_univ]

end Sew

end Lift
end Vision
end BridgeSpectrum

