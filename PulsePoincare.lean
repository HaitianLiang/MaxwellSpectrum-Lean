import PulseCenter

/-! The physical Poincaré lower estimate on the exponentially expanding support window. For every fixed compactly supported test the window eventually contains its support. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


def pulseRates (hn : 3 ≤ n) (T : ℝ) : Set ℝ :=
  {s | ∀ f, testClass f → pulseSupport T f →
    s * physicalVariance hn T f ≤ physicalEnergy hn T f}

def pulseGap (hn : 3 ≤ n) (T : ℝ) := sSup (pulseRates hn T)

theorem pulse_poincare (hn : 3 ≤ n) {u : ℝ} (hu : 1/4 < u) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, exp (-u/T) ∈ pulseRates hn T := by
  have h := exp_dominate (spatialFactor n) (by norm_num : -(3/2:ℝ)*1^2 < -(1/4))
  filter_upwards [self_mem_nhdsWithin,h,pulse_centered hn (by norm_num : (0:ℝ)<1/4) le_rfl hu]
    with T ht ha hc
  have ht' : 0 < T := ht
  intro f hf hs
  obtain ⟨y,c,hz,he,hv,hy⟩ := pulse_center hn ht' (by norm_num : (0:ℝ)<1/4) hf
  refine (mul_le_mul_of_nonneg_left hv (exp_pos _).le).trans (le_trans ?_ he)
  by_cases hm : ‖inclusion hn T y‖^2 = 0
  · rw [hm,mul_zero]; exact energy_positive hn T y
  have hp := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hm)
  apply hc ht' y hz
  refine (pulse_supported_tail hn ht' hf hs c hy).trans_lt (mul_lt_mul_of_pos_right ?_ hp)
  rw [mul_comm]
  exact lt_of_le_of_lt ha (exp_lt_exp.mpr (div_lt_div_of_pos_right (by norm_num) ht'))

theorem pulse_radius_grows (R : ℝ) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, R ≤ pulseRadius T/2 := by
  have h := exp_dominate (2*R) (by norm_num : (0:ℝ)<1/1024)
  filter_upwards [h] with T ht
  rw [zero_div,exp_zero,mul_one] at ht
  unfold pulseRadius
  linarith

theorem pulse_fixed_support (hn : 3 ≤ n) {u : ℝ} (hu : 1/4 < u) (R : ℝ) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, ∀ f, testClass f → (∀ z, R ≤ ‖z.2‖ → f z = 0) →
      exp (-u/T)*physicalVariance hn T f ≤ physicalEnergy hn T f := by
  filter_upwards [pulse_poincare hn hu,pulse_radius_grows R] with T ht hR
  exact fun f hf hs => ht f hf fun z hz => hs z (hR.trans hz)

theorem pulse_each_test (hn : 3 ≤ n) {u : ℝ} (hu : 1/4 < u)
    {f : Full n → ℝ} (hf : testClass f) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, exp (-u/T)*physicalVariance hn T f ≤ physicalEnergy hn T f := by
  obtain ⟨R,_,hR⟩ := hf.2
  filter_upwards [pulse_fixed_support hn hu R] with T h
  exact h f hf hR

theorem pulse_competitor (hn : 3 ≤ n) {u : ℝ} (hu : 1/4 < u) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, physicalGap hn T < exp (-u/T) →
      ∃ f, testClass f ∧ physicalEnergy hn T f < exp (-u/T) * physicalVariance hn T f ∧
      (∃ z, pulseRadius T/2 ≤ ‖z.2‖ ∧ f z ≠ 0) ∧
      ∃ a : ℝ, exp (-(1/8)/T) * physicalVariance hn T f ≤
        ∫ z in exterior n (pulseRadius T), (f z.val-a)^2 ∂maxwellMeasure hn T := by
  filter_upwards [self_mem_nhdsWithin,pulse_poincare hn hu,
    pulse_centered hn (by norm_num : (0:ℝ)<1/4) le_rfl hu] with T ht hP hC
  have ht' : 0 < T := ht
  intro h
  obtain ⟨f,hf,he⟩ := (physical_poincare hn ht').2.2 _ h
  obtain ⟨y,c,hz,hE,hv,hy⟩ := pulse_center hn ht' (by norm_num : (0:ℝ)<1/4) hf
  refine ⟨f,hf,he,?_,c,?_⟩
  · have hn' : ¬pulseSupport T f := fun hq => (not_le.mpr he) (hP f hf hq)
    unfold pulseSupport at hn'
    push_neg at hn'
    exact hn'
  refine (mul_le_mul_of_nonneg_left hv (exp_pos _).le).trans ?_
  rw [← pulseRestrict_eq _ _ hy]
  apply not_lt.mp
  intro hq
  exact (not_le.mpr he) ((mul_le_mul_of_nonneg_left hv (exp_pos _).le).trans ((hC ht' y hz hq).trans hE))

end Roots
end MaxwellNetwork
