import WindBridge

/-! Cancel the posterior normalizer while retaining a common factor in both directions of the comparison. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


def windScale (hn : 3 ≤ n) (T : ℝ) :=
  (windMass hn T)⁻¹ * (prefloor n (T/2) * windPeak n T)

def windLoss (n : ℕ) := lossConst n * windFactor n

def windBound (n : ℕ) := windLoss n * (baseline n)⁻¹

theorem windLoss_finite (hn : 3 ≤ n) : windLoss n < ⊤ :=
  ENNReal.mul_lt_top (loss_finite hn) (windFactor_finite n)

theorem windBound_finite (hn : 3 ≤ n) : windBound n < ⊤ :=
  ENNReal.mul_lt_top (windLoss_finite hn) (ENNReal.inv_lt_top.mpr (baseline_pos n))

theorem wind_cancel (hn : 3 ≤ n) {T : ℝ} (ht : 0 < T) :
    (windMass hn T)⁻¹ * windMass hn T = 1 := by
  let b := ray (originIndex hn)
  have h := wrapped_range (half_pos ht) b
  have he := evidence_range (prior hn T) hn (half_pos ht) (quotientPoint (b,0))
  exact ENNReal.inv_mul_cancel (mul_ne_zero h.1.ne' he.1.ne') (ENNReal.mul_lt_top h.2 he.2).ne

theorem wind_scale_le (hn : 3 ≤ n) {T : ℝ} (ht : 0 < T) :
    windScale hn T ≤ (baseline n)⁻¹ := by
  have h := mul_le_mul_left' (factor_ray hn ht (originIndex hn)) (windMass hn T)⁻¹
  change _ ≤ (windMass hn T)⁻¹ * windMass hn T at h
  rw [wind_cancel hn ht,← mul_assoc,← mul_assoc] at h
  calc
    _ = windScale hn T * baseline n * (baseline n)⁻¹ := by
      rw [mul_assoc,ENNReal.mul_inv_cancel (baseline_pos n).ne' (baseline_finite n).ne,mul_one]
    _ ≤ _ := by
      apply mul_le_of_le_one_left'
      unfold windScale windPeak
      rwa [← mul_assoc]

theorem wind_dominated (hn : 3 ≤ n) {T : ℝ} (ht : 0 < T) (i : Fin n)
    {g : Torus n → ℝ≥0∞} (hg : Measurable g) :
    windScale hn T * windCloud (T/2) i g ≤ windObservable hn T g := by
  have h := mul_le_mul_left' (wind_lower hn ht i hg) (windMass hn T)⁻¹
  rw [← mul_assoc,← mul_assoc _ (windMass hn T),wind_cancel hn ht,one_mul] at h
  exact h

theorem wind_dominates (hn : 3 ≤ n) {T : ℝ} (ht : 0 < T) (hs : T/2 ≤ 1)
    (hv : speed n (T/2) ≤ 1) {g : Torus n → ℝ≥0∞} (hg : Measurable g) :
    ENNReal.ofReal (T/2)^n * windObservable hn T g ≤
      windLoss n * windScale hn T * ∑ j, windCloud (T/2) j g := by
  have h := mul_le_mul_left' (wind_upper hn ht hs hv hg) (windMass hn T)⁻¹
  rw [mul_left_comm,← mul_assoc _ (windMass hn T),wind_cancel hn ht,one_mul] at h
  refine h.trans (le_of_eq ?_)
  unfold windLoss windScale
  ac_rfl

theorem wind_plain_upper (hn : 3 ≤ n) {T : ℝ} (ht : 0 < T) (hs : T/2 ≤ 1)
    (hv : speed n (T/2) ≤ 1) {g : Torus n → ℝ≥0∞} (hg : Measurable g) :
    ENNReal.ofReal (T/2)^n * windObservable hn T g ≤
      windBound n * ∑ j, windCloud (T/2) j g :=
  (wind_dominates hn ht hs hv hg).trans
    (mul_le_mul_right' (mul_le_mul_left' (wind_scale_le hn ht) _) _)

end Roots
end MaxwellNetwork
