import PulseRestriction

/-! One per-function estimate on the smooth core. No assertion about all members of a form domain is taken as an input. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


theorem pulse_local (hn : 3 ≤ n) {r : ℝ} (hr : 0 < r) (hs : r ≤ 1/4) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ T : ℝ in 𝓝[>] 0,
      ∀ f, testClass f → pulseOuter hn T f < exp (-(1/8)/T) * secondMoment hn T f →
        windResidual hn T r f ≤ windAllowance hn T ε f := by
  let δ : ℝ := min (1/8) (1/8)/2
  have hd : 0 < δ := by norm_num [δ]
  let a := min δ (min (1/8) (r^2))
  have ha : 0 < a := lt_min hd (lt_min (by norm_num) (by positivity))
  have h₁ : a ≤ δ := min_le_left _ _
  have h₂ : a ≤ 1/8 := (min_le_right _ _).trans (min_le_left _ _)
  have h₃ : a ≤ r^2 := (min_le_right _ _).trans (min_le_right _ _)
  have hV : windVolume n < ⊤ := measure_ball_lt_top
  have hb := wind_absorb_both hn (driftTotal_finite hn) (windVolume_pos n) hV (driftDegree n)
    (half_lt_self ha)
  refine ⟨a/2,half_pos ha,?_⟩
  filter_upwards [self_mem_nhdsWithin,radial_reduction hn hr hs,pulse_compare hn (by norm_num : (0:ℝ) < 1/8),hb] with T ht hR hD hB
  have ht' : 0 < T := ht
  intro f hf ho
  have h₀ : ENNReal.ofReal (pulseOuter hn T f) ≤ windAllowance hn T (1/8) f := by
    refine le_trans ?_ le_self_add
    rw [← ENNReal.ofReal_mul (exp_pos _).le]
    exact ENNReal.ofReal_le_ofReal ho.le
  have h' := ((hD f hf).1 h₀).trans (wind_allowance_mono hn ht' h₁ f)
  have hp : 0 < windVolume n * ENNReal.ofReal (T/2)^driftDegree n :=
    pos_iff_ne_zero.mpr (mul_ne_zero (windVolume_pos n).ne'
      (pow_ne_zero _ (ENNReal.ofReal_pos.mpr (half_pos ht')).ne'))
  exact drift_cancel_le hp (ENNReal.mul_lt_top hV (ENNReal.pow_lt_top ENNReal.ofReal_lt_top))
    ((hR f hf).trans ((driftRhs_bound hn ht' h₂ h₃ h').trans (hB f)))


theorem pulse_local_real (hn : 3 ≤ n) {r : ℝ} (hr : 0 < r) (hs : r ≤ 1/4) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ T : ℝ in 𝓝[>] 0,
      ∀ f, testClass f → pulseOuter hn T f < exp (-(1/8)/T) * secondMoment hn T f →
        secondMoment hn T f - ‖scores hn T r f‖^2 ≤
          exp (-ε/T)*secondMoment hn T f + exp ((1/4-ε)/T)*physicalEnergy hn T f := by
  obtain ⟨ε,he,h⟩ := pulse_local hn hr hs
  refine ⟨ε,he,?_⟩
  filter_upwards [h] with T hT
  intro f hf ho
  have hm : 0 ≤ secondMoment hn T f := integral_nonneg fun _ => sq_nonneg _
  have hE : 0 ≤ physicalEnergy hn T f :=
    sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have hh := hT f hf ho
  rwa [windResidual,windAllowance,← ENNReal.ofReal_mul (exp_pos _).le,
    ← ENNReal.ofReal_mul (exp_pos _).le,← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hh

end Roots
end MaxwellNetwork
