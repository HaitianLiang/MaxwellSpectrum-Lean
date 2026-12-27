import DriftReturn

/-! Equivalence with one radial test at a prescribed spatial scale. The fixed angular turns and the short spatial box impose no additional assumptions. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


def driftTotal (n : ℕ) :=
  2 * (2 * windVolume n + 2 * (driftCoreConst n + windReverseConst n)) + (windE n + windM n)

theorem driftTotal_finite (hn : 3 ≤ n) : driftTotal n < ⊤ := by
  have h₂ : (2:ℝ≥0∞) < ⊤ := by norm_num
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top h₂ (ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top h₂ measure_ball_lt_top,ENNReal.mul_lt_top h₂ (ENNReal.add_lt_top.mpr
    ⟨driftCore_finite hn,windReverse_fin hn⟩)⟩),ENNReal.add_lt_top.mpr ⟨windE_fin hn,windM_fin hn⟩⟩

theorem driftRhs_bound (hn : 3 ≤ n) {T r δ : ℝ} (ht : 0 < T)
    (hd : δ ≤ 1/8) (hr : δ ≤ r^2) {f : Full n → ℝ}
    (h : driftRadial hn T f ≤ windAllowance hn T δ f) :
    driftRhs hn T r f ≤ driftTotal n * windAllowance hn T δ f := by
  let A := windAllowance hn T δ f
  let E := ENNReal.ofReal (physicalEnergy hn T f)
  let M := ENNReal.ofReal (secondMoment hn T f)
  have hE : E ≤ A :=
    (le_mul_of_one_le_left' (ENNReal.one_le_ofReal.mpr (one_le_exp
      (div_nonneg (by linarith : 0 ≤ 1/4-δ) ht.le)))).trans le_add_self
  have hM : windLeak T r * M ≤ A :=
    (mul_le_mul_right' (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr
      (div_le_div_of_nonneg_right (neg_le_neg hr) ht.le))) _).trans le_self_add
  have hU : driftToll (T/2) * E ≤ A := by
    refine le_trans (mul_le_mul_right' ?_ E) (le_add_self :
      ENNReal.ofReal (exp ((1/4-δ)/T)) * E ≤ A)
    rw [driftToll,show (1/64:ℝ)/(T/2) = (1/32)/T by ring]
    exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) ht.le))
  have hV : driftDiscount T * M ≤ A :=
    (mul_le_mul_right' (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr
      (div_le_div_of_nonneg_right (show -1 ≤ -δ by linarith) ht.le))) _).trans le_self_add
  rw [driftTotal,add_mul,mul_assoc 2 (_+_),add_mul,mul_assoc 2 (_+_),add_mul,
    add_mul (windE _),driftRhs,mul_left_comm (driftDiscount T),mul_assoc (windM n)]
  exact add_le_add (mul_le_mul_left' (add_le_add (mul_le_mul_left' h _)
      (mul_le_mul_left' (add_le_add (mul_le_mul_left' hU _) (mul_le_mul_left' hV _)) _)) _)
    (add_le_add (mul_le_mul_left' hE _) (mul_le_mul_left' hM _))

theorem local_from_radial (hn : 3 ≤ n) {r δ : ℝ} (hr : 0 < r) (hs : r ≤ 1/4) (hd : 0 < δ)
    (h : ∀ᶠ T : ℝ in 𝓝[>] 0, RadialControl hn T δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ T : ℝ in 𝓝[>] 0, Localizes hn T r ε := by
  let a := min δ (min (1/8) (r^2))
  have ha : 0 < a := lt_min hd (lt_min (by norm_num) (by positivity))
  have h₁ : a ≤ δ := min_le_left _ _
  have h₂ : a ≤ 1/8 := (min_le_right _ _).trans (min_le_left _ _)
  have h₃ : a ≤ r^2 := (min_le_right _ _).trans (min_le_right _ _)
  have hV : windVolume n < ⊤ := measure_ball_lt_top
  have hb := wind_absorb_both hn (driftTotal_finite hn) (windVolume_pos n) hV (driftDegree n)
    (half_lt_self ha)
  refine ⟨a/2,half_pos ha,?_⟩
  filter_upwards [self_mem_nhdsWithin,radial_reduction hn hr hs,h,hb] with T ht hR hD hB
  have ht' : 0 < T := ht
  rw [wind_iff]
  intro f hf
  have h' := (hD f hf).trans (wind_allowance_mono hn ht' h₁ f)
  have hp : 0 < windVolume n * ENNReal.ofReal (T/2)^driftDegree n :=
    pos_iff_ne_zero.mpr (mul_ne_zero (windVolume_pos n).ne'
      (pow_ne_zero _ (ENNReal.ofReal_pos.mpr (half_pos ht')).ne'))
  exact drift_cancel_le hp (ENNReal.mul_lt_top hV (ENNReal.pow_lt_top ENNReal.ofReal_lt_top))
    ((hR f hf).trans ((driftRhs_bound hn ht' h₂ h₃ h').trans (hB f)))

theorem radial_iff_localizes (hn : 3 ≤ n) {r : ℝ} (hr : 0 < r) (hs : r ≤ 1/4) :
    (∃ δ : ℝ, 0 < δ ∧ ∀ᶠ T : ℝ in 𝓝[>] 0, RadialControl hn T δ) ↔
    (∃ δ : ℝ, 0 < δ ∧ ∀ᶠ T : ℝ in 𝓝[>] 0, Localizes hn T r δ) := by
  constructor
  · rintro ⟨δ,hd,h⟩
    exact local_from_radial hn hr hs hd h
  rintro ⟨δ,hd,h⟩
  exact ⟨δ/2,half_pos hd,radial_from_local hn hr hs hd h⟩

theorem radial_to_spectrum (hn : 3 ≤ n)
    (h : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ T : ℝ in 𝓝[>] 0, RadialControl hn T δ) :
    (∀ᶠ T : ℝ in 𝓝[>] 0, 0 < physicalGap hn T ∧
      (∀ j : Fin n, 0 < j.val → lowValue (inclusion hn T) j.val = physicalGap hn T) ∧
      Module.finrank ℝ (weakSpace (inclusion hn T) (physicalGap hn T)) = n - 1) ∧
    Tendsto (fun T => T * log (physicalGap hn T)) (𝓝[>] 0) (𝓝 (-(1/4))) ∧
    ∀ j : ℝ → ℕ, (∀ᶠ T : ℝ in 𝓝[>] 0, 0 < j T ∧ j T < n) →
      Tendsto (fun T => T * log (lowValue (inclusion hn T) (j T))) (𝓝[>] 0) (𝓝 (-(1/4))) :=
  spatial_to_spectrum hn ((spatial_iff_localizes hn (by norm_num : (0:ℝ) < 1/4) le_rfl).mpr
    ((radial_iff_localizes hn (by norm_num : (0:ℝ) < 1/4) le_rfl).mp h))

end Roots
end MaxwellNetwork
