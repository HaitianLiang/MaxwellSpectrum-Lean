import WindShorten

/-! An integrated shortening estimate valid for every nonnegative observable on the quotient, even far from all wells. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


def windIntegral (t : ℝ) (b : Coord n) (f : Torus n → ℝ≥0∞) :=
  ∫⁻ y, radial t (b-y) * f (project y) ∂angleLaw n t

theorem wind_cost {t d : ℝ} (ht : 0 < t) {x y : Coord n}
    (h : d ≤ lengthSq x - lengthSq y) :
    radial t x ≤ ENNReal.ofReal (exp (-d/(2*t))) * radial t y := by
  unfold radial
  rw [← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,← add_div]
  exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr
    (div_le_div_of_nonneg_right (by linarith) (by positivity)))

theorem wind_reduce {t : ℝ} (ht : 0 < t) (j : Fin n) (r : Shift n)
    {f : Torus n → ℝ≥0∞} (hf : Measurable f) :
    windIntegral t (ray j + shift r) f ≤
    ENNReal.ofReal (exp (-shift r j/(2*t))) * (2 * windIntegral t (ray j) f) := by
  let b := ray j + shift r
  let c := ENNReal.ofReal (exp (-shift r j/(2*t)))
  let g (y : Coord n) := radial t (b-y) * f (project y) / radial t y
  have hg : Measurable g := (((radial_meas _).comp (measurable_const.sub measurable_id)).mul
    (hf.comp project_meas)).div (radial_meas _)
  have hc (y) : radial t y * g y = radial t (b-y) * f (project y) :=
    ENNReal.mul_div_cancel (radial_pos _ _).ne' ENNReal.ofReal_ne_top
  let A (y : Coord n) := radial t (y-shift r) * g y
  let B (y : Coord n) := radial t (ray j-y) * f (project y)
  have hA : Measurable A := ((radial_meas _).comp (measurable_id.sub_const _)).mul hg
  have hB : Measurable B := ((radial_meas _).comp (measurable_const.sub measurable_id)).mul
    (hf.comp project_meas)
  have h : (∫⁻ y, A y ∂angleLaw n t) = windIntegral t (ray j) f := by
    unfold A
    rw [← angle_translate ht (shift_sum r) hg]
    refine lintegral_congr fun y => ?_
    rw [hc,shift_project,show b - (y + shift r) = ray j-y by unfold b; abel]
  calc
    _ ≤ ∫⁻ y, c * (A y + B y) ∂angleLaw n t := by
      refine lintegral_mono fun y => ?_
      rcases winding_drop j r y with h₁|h₂
      · rw [← hc]
        refine le_trans (mul_le_mul_right' (wind_cost ht h₁) (g y)) ?_
        rw [mul_assoc]
        exact mul_le_mul_left' le_self_add _
      refine le_trans (mul_le_mul_right' (wind_cost ht h₂) (f (project y))) ?_
      rw [mul_assoc]
      exact mul_le_mul_left' le_add_self _
    _ = _ := by
      rw [lintegral_const_mul _ (hA.add hB),lintegral_add_left hA,h,two_mul (windIntegral _ _ _)]
      rfl

end Roots
end MaxwellNetwork
