import WindAbsorb

/-! Equivalence of the previous localization assertion to a single same-angle spatial difference inequality, up to reducing the positive slack. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


def windTotal (n : ℕ) := 2 + (windE n + windM n)

theorem windTotal_finite (hn : 3 ≤ n) : windTotal n < ⊤ :=
  ENNReal.add_lt_top.mpr ⟨by norm_num,ENNReal.add_lt_top.mpr ⟨windE_fin hn,windM_fin hn⟩⟩

theorem wind_local_from_spatial (hn : 3 ≤ n) {r δ : ℝ} (hr : 0 < r) (hs : r ≤ 1/4)
    (hd : 0 < δ) (hl : ∀ᶠ T : ℝ in 𝓝[>] 0, SpatialOscillation hn T δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ T : ℝ in 𝓝[>] 0, Localizes hn T r ε := by
  let d := min δ (min (r^2) (1/4))
  have hp : 0 < d := lt_min hd (lt_min (by positivity) (by norm_num))
  have h₁ : d ≤ δ := min_le_left _ _
  have h₂ : d ≤ r^2 := (min_le_right _ _).trans (min_le_left _ _)
  have h₃ : d ≤ 1/4 := (min_le_right _ _).trans (min_le_right _ _)
  have hV : windVolume n < ⊤ := measure_ball_lt_top
  have hb := wind_absorb_both hn (windTotal_finite hn) (windVolume_pos n) hV (n+spatialDim n)
    (half_lt_self hp)
  refine ⟨d/2,half_pos hp,?_⟩
  filter_upwards [short_time_speed (n := n) zero_lt_one,hl,hb] with T hT hL hB
  obtain ⟨ht,hu,hv⟩ := hT
  rw [wind_iff]
  intro f hf
  let A := windAllowance hn T d f
  have hE : ENNReal.ofReal (physicalEnergy hn T f) ≤ A :=
    (le_mul_of_one_le_left' (ENNReal.one_le_ofReal.mpr (one_le_exp
      (div_nonneg (sub_nonneg.mpr h₃) ht.le)))).trans le_add_self
  have hM : windLeak T r * ENNReal.ofReal (secondMoment hn T f) ≤ A :=
    (mul_le_mul_right' (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr
      (div_le_div_of_nonneg_right (neg_le_neg h₂) ht.le))) _).trans le_self_add
  have hD : windSpatial hn T f ≤ A := (hL f hf).trans (wind_allowance_mono hn ht h₁ f)
  let V := windVolume n * ENNReal.ofReal (T/2)^(n+spatialDim n)
  have h : V * windResidual hn T r f ≤ V * windAllowance hn T (d/2) f := by
    refine (wind_spatial_reduction hn ht hu hv hr hs hf).trans (le_trans ?_ (hB f))
    rw [windTotal,add_mul,add_mul,mul_assoc (windM n)]
    exact add_le_add (mul_le_mul_left' hD 2) (add_le_add
      (mul_le_mul_left' hE _) (mul_le_mul_left' hM _))
  have hz : V ≠ 0 := mul_ne_zero (windVolume_pos n).ne'
    (pow_ne_zero _ (ENNReal.ofReal_pos.mpr (half_pos ht)).ne')
  have hf' : V < ⊤ := ENNReal.mul_lt_top hV (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
  simpa only [← mul_assoc,ENNReal.inv_mul_cancel hz hf'.ne,one_mul] using mul_le_mul_left' h V⁻¹

theorem wind_spatial_from_local (hn : 3 ≤ n) {r δ : ℝ} (hr : 0 < r) (hs : r ≤ 1/4)
    (hd : 0 < δ) (hl : ∀ᶠ T : ℝ in 𝓝[>] 0, Localizes hn T r δ) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, SpatialOscillation hn T (δ/2) := by
  have hb := wind_absorb_both hn (windReverse_fin hn) (show (0:ℝ≥0∞) < 1 by simp)
    (by simp) 0 (half_lt_self hd)
  simp only [pow_zero,one_mul] at hb
  filter_upwards [short_time_speed (n := n) zero_lt_one,hl,hb] with T hT hL hB
  obtain ⟨ht,hu,hv⟩ := hT
  intro f hf
  exact (wind_reverse hn ht hu hv hr hs hf).trans
    ((mul_le_mul_left' ((wind_iff hn T r δ).mp hL f hf) _).trans (hB f))

theorem spatial_iff_localizes (hn : 3 ≤ n) {r : ℝ} (hr : 0 < r) (hs : r ≤ 1/4) :
    (∃ δ : ℝ, 0 < δ ∧ ∀ᶠ T : ℝ in 𝓝[>] 0, SpatialOscillation hn T δ) ↔
    (∃ δ : ℝ, 0 < δ ∧ ∀ᶠ T : ℝ in 𝓝[>] 0, Localizes hn T r δ) := by
  constructor
  · rintro ⟨δ,hd,h⟩
    exact wind_local_from_spatial hn hr hs hd h
  rintro ⟨δ,hd,h⟩
  exact ⟨δ/2,half_pos hd,wind_spatial_from_local hn hr hs hd h⟩

end Roots
end MaxwellNetwork
