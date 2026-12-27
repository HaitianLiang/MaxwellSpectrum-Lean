import PulseQuadratic

/-! Bounds at a spatially adaptive terminal time fraction. Constants are uniform in the angles and in the winding. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


def pulseSize (q : Space n) := 1 + spatialSq q
def pulseFraction (q : Space n) := 1/pulseSize q

theorem pulseSize_ge (hn : 3 ≤ n) (q : Space n) : 1 ≤ pulseSize q :=
  le_add_of_nonneg_right ((sq_nonneg _).trans (spatial_sq_bound hn q))

theorem pulseFraction_range (hn : 3 ≤ n) (q : Space n) :
    0 < pulseFraction q ∧ pulseFraction q ≤ 1 := by
  have h := pulseSize_ge hn q
  exact ⟨one_div_pos.mpr (by linarith),(div_le_one (by linarith : 0 < pulseSize q)).mpr h⟩

theorem pulse_scaled_budget (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t) (hs : t ≤ 1) (q : Space n) :
    (1 + pulseBudget n t q) * t^2 ≤ pulseBound n * pulseSize q := by
  have ha := pulseExpense_nn hn
  have hp := pulseSlope_pos hn
  have hh := pulseConst_pos
  have hr := pulseSize_ge hn q
  have hv := spatial_sq_bound hn q
  have he : (1 + pulseBudget n t q) * t^2 = t^2 + ‖q‖^2*totalExpense n +
      ((n:ℝ)*(2/pulseSlope n))*t + (n*pulseConst)*t^2 := by
    unfold pulseBudget pulseCost
    field_simp
    ring
  have h₁ : t^2 ≤ pulseSize q := (pow_le_one₀ ht.le hs).trans hr
  have h₂ : ‖q‖^2 ≤ 4*pulseSize q := by unfold pulseSize at *; linarith
  rw [he,pulseBound]
  linarith only [h₁,mul_le_mul_of_nonneg_right h₂ ha,
    mul_le_mul_of_nonneg_left (hs.trans hr) (show 0 ≤ (n:ℝ)*(2/pulseSlope n) by positivity),
    mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (n:ℝ)*pulseConst by positivity)]

def pulseCurvature (n : ℕ) := 2*pulseBound n^2+8

theorem pulse_scaled_quadratic (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t) (hs : t ≤ 1) (q : Space n) :
    pulseFraction q * pulseQuadratic n t q ≤ pulseCurvature n * pulseSize q / t^4 := by
  have hr := pulseSize_ge hn q
  have hp : 0 < pulseSize q := by linarith
  have hb := pulseBudget_nn hn ht q
  have ha := pow_le_pow_left₀ (by positivity) (pulse_scaled_budget hn ht hs q) 2
  have hc : t^4 ≤ pulseSize q ^ 2 :=
    (pow_le_one₀ ht.le hs).trans (one_le_pow₀ hr)
  unfold pulseFraction pulseQuadratic pulseCurvature
  rw [one_div,inv_mul_le_iff₀ hp,← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [ha,hc]

theorem pulse_posterior_scaled (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t) (hu : t ≤ 1)
    (hs : speed n t ≤ 1) (y d : Coord n) (q : Space n) :
    ENNReal.ofReal (pulseFraction q) *
      (∫⁻ w, ENNReal.ofReal ((1+pulseSum hn t y d w q)^2) * pinWeight hn t y d w q ∂batch n) ≤
      ENNReal.ofReal (pulseCurvature n * pulseSize q / t^4) * profile hn t y d q := by
  refine (mul_le_mul_left' (pulse_posterior_square hn ht hs y d q) _).trans ?_
  rw [← mul_assoc,← ENNReal.ofReal_mul (pulseFraction_range hn q).1.le]
  exact mul_le_mul_right' (ENNReal.ofReal_le_ofReal (pulse_scaled_quadratic hn ht hu q)) _

end Roots
end MaxwellNetwork
