import PulseInterior

/-! Only the value at the initial point can produce an uncontrolled exterior contribution. Its contracted partner is exponentially small in L². -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


open Metric

def pulseOuter (hn : 3 ≤ n) (T : ℝ) (f : Full n → ℝ) :=
  ∫ z in exterior n (pulseRadius T), (f z.val)^2 ∂maxwellMeasure hn T

theorem pulse_outer_ofReal (hn : 3 ≤ n) {T : ℝ} (ht : 0 < T) {f : Full n → ℝ} (hf : testClass f) :
    ENNReal.ofReal (pulseOuter hn T f) =
      ∫⁻ z in exterior n (pulseRadius T), ENNReal.ofReal ((f z.val)^2) ∂maxwellMeasure hn T :=
  ofReal_integral_eq_lintegral_ofReal (entry_mem hn ht hf none).integrable_sq.restrict
    (ae_of_all _ fun _ => sq_nonneg _)

theorem pulse_exterior_contract (hn : 3 ≤ n) {T : ℝ} (ht : 0 < T) (hu : T/2 ≤ 1/2)
    {f : Full n → ℝ} (hf : testClass f) :
    driftVolume n T * (∫⁻ z in exterior n 1,
        ENNReal.ofReal ((f (shrinkPoint (driftScale T) z.val))^2) ∂maxwellMeasure hn T) ≤
      driftDiscount T * ENNReal.ofReal (secondMoment hn T f) := by
  let g := fun z : Full n => ENNReal.ofReal ((f z)^2)
  let a := driftScale T
  let D := driftDiscount T
  have hg : Measurable g := ((full_test_meas hn hf).pow_const (2:ℕ)).ennreal_ofReal
  obtain ⟨ha,hb⟩ := driftScale_bounds ht hu
  have h := dilation_law hn ht ha (by linarith) ((measurable_const (a := D)).mul hg)
  have hi : Integrable (fun z : State n => (f z.val)^2) (maxwellMeasure hn T) :=
    (entry_mem hn ht hf none).integrable_sq
  rw [secondMoment,ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)]
  rw [lintegral_const_mul' _ _ (show D ≠ ⊤ from ENNReal.ofReal_ne_top)] at h
  have h' := mul_le_mul_left' h (driftVolume n T)
  rw [← mul_assoc,drift_volume_cancel ht,one_mul] at h'
  refine le_trans (mul_le_mul_left' (le_trans (setLIntegral_mono' (exterior_meas n 1)
    (g := fun z : State n => tiltSpace (T/2) a z.val.2 ^ 2 * (D * g (shrinkPoint a z.val))) ?_)
    (setLIntegral_le_lintegral _ _)) _) h'
  intro z hz
  have hv : 1 ≤ ‖z.val.2‖ := hz
  have hq : 1 ≤ spatialSq z.val.2 := by nlinarith [spatial_sq_bound hn z.val.2]
  simp only [← mul_assoc]
  apply le_mul_of_one_le_left'
  rw [tiltSpace,show D = driftDiscount T from rfl,driftDiscount,← ENNReal.ofReal_pow (exp_pos _).le,
    ← ENNReal.ofReal_mul (by positivity),sq,← exp_add,← exp_add,
    mul_div_cancel₀ T (by norm_num : (2:ℝ) ≠ 0),← add_div,← add_div,
    ENNReal.one_le_ofReal,one_le_exp_iff]
  apply div_nonneg _ ht.le
  have h₁ : 1/2 ≤ 1-a^2 := by unfold a; nlinarith
  nlinarith [mul_le_mul h₁ hq zero_le_one (show 0 ≤ 1-a^2 by linarith)]

theorem pulse_contract_small (hn : 3 ≤ n) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, ∀ f : Full n → ℝ, testClass f →
      (∫⁻ z in exterior n 1, ENNReal.ofReal ((f (shrinkPoint (driftScale T) z.val))^2)
        ∂maxwellMeasure hn T) ≤ ENNReal.ofReal (exp (-(1/2)/T)) * ENNReal.ofReal (secondMoment hn T f) := by
  have h := wind_absorb (show (1:ℝ≥0∞)<⊤ by simp) (show (0:ℝ≥0∞)<1 by simp)
    (by simp) (2*spatialDim n) (by norm_num : (-1:ℝ)< -(1/2))
  filter_upwards [h,short_time_speed (n := n) (by norm_num : (0:ℝ)<1/2)] with T hT ht
  intro f hf
  simp only [one_mul] at hT
  have hp : 0 < driftVolume n T :=
    pos_iff_ne_zero.mpr (pow_ne_zero _ (ENNReal.ofReal_pos.mpr (half_pos ht.1)).ne')
  refine drift_cancel_le hp (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
    ((pulse_exterior_contract hn ht.1 ht.2.1 hf).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_right' hT _

end Roots
end MaxwellNetwork
