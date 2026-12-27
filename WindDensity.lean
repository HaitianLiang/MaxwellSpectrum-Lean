import WindRotate

/-! A fixed reference measure for all times and the rotation invariance of its square. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


def windWeight (x : Coord n) := stdWeight x * radial 1 (offset 1 x)
def windBase (n : ℕ) := (volume : Measure (Coord n)).withDensity windWeight

theorem windWeight_meas : Measurable (windWeight (n := n)) :=
  stdWeight_meas.mul ((radial_meas _).comp (offset_meas _))

theorem windBase_eq {t : ℝ} (ht : 0 < t) {F : Coord n → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ x, F (offset t x) ∂windBase n) = ∫⁻ y, radial t y * F y ∂angleLaw n t := by
  have h : Measurable (fun x => F (offset t x)) := hf.comp (offset_meas t)
  have h' : Measurable (fun x => radial t (offset t x) * F (offset t x)) :=
    ((radial_meas _).mul hf).comp (offset_meas _)
  rw [windBase,lintegral_withDensity_eq_lintegral_mul _ windWeight_meas h,
    angleLaw,lintegral_map ((radial_meas _).mul hf) (offset_meas _),vector_density,
    lintegral_withDensity_eq_lintegral_mul _ stdWeight_meas h']
  refine lintegral_congr fun x => ?_
  simp only [Pi.mul_apply,windWeight,mul_assoc]
  rw [radial,radial,offset_length _ ht,offset_length _ one_pos]
  congr 4
  field_simp
  ring

theorem windBase_total (n : ℕ) : windBase n Set.univ = baseline n := by
  simpa only [lintegral_const,one_mul,mul_one,baseline] using
    windBase_eq (n := n) one_pos (measurable_const (a := (1:ℝ≥0∞)))

instance windBase_finite (n : ℕ) : IsFiniteMeasure (windBase n) :=
  ⟨by rw [windBase_total]; exact baseline_finite n⟩

theorem windOffset_linear (t u : ℝ) (p : WindPair n) :
    (offset t (windTurn u p).1,offset t (windTurn u p).2) =
    windTurn u (offset t p.1,offset t p.2) := by
  ext <;> simp only [offset,center,windTurn,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    sum_add_distrib,sum_sub_distrib,← mul_sum] <;> ring

theorem windTurn_length (u : ℝ) (p : WindPair n) :
    lengthSq (windTurn u p).1 + lengthSq (windTurn u p).2 =
    lengthSq p.1 + lengthSq p.2 := by
  unfold lengthSq
  rw [← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [windTurn,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  linear_combination ((p.1 i)^2+(p.2 i)^2) * Real.sin_sq_add_cos_sq u

theorem windTurn_radial (u : ℝ) (p : WindPair n) :
    radial 1 (windTurn u p).1 * radial 1 (windTurn u p).2 =
    radial 1 p.1 * radial 1 p.2 := by
  unfold radial
  rw [← ENNReal.ofReal_mul (exp_pos _).le,← ENNReal.ofReal_mul (exp_pos _).le,
    ← exp_add,← exp_add,← add_div,← add_div,← neg_add,← neg_add,windTurn_length]

theorem windTurn_weight (u : ℝ) (p : WindPair n) :
    windWeight (windTurn u p).1 * windWeight (windTurn u p).2 =
    windWeight p.1 * windWeight p.2 := by
  have he := windTurn_radial u (offset 1 p.1,offset 1 p.2)
  rw [← windOffset_linear] at he
  simp only at he
  simp only [windWeight,stdWeight_formula]
  rw [mul_mul_mul_comm (_ * _) (radial _ _) (_ * _) (radial _ _), he,
    mul_mul_mul_comm _ (radial _ _) _ (radial _ _),windTurn_radial]
  ac_rfl

end Roots
end MaxwellNetwork
