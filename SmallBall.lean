import Oscillation

/-! A uniform lower-tail estimate at every dyadic scale for the random covariance determinant. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
open Pair.Rotating

namespace Sew
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (B : PinnedGaussian μ) [IsProbabilityMeasure μ]

theorem rare (hB : BridgeLaw B) {t τ r : ℝ} (ht : 0 < t) (hs : 0 < τ) (k : ℕ)
    (hy : t ≤ τ*(2^k)^2) (hr : 4^k*(2*r) ≤ contrast t/32) (a l : ℝ) :
    μ (smallDet B τ a l r) ≤ ENNReal.ofReal (1-contrast t/32) := by
  let D := smallDet B τ a l r
  let f := meanTurn B τ a l (2^k)
  have hD : MeasurableSet D := small_meas B _ _ _ _
  have hi : Integrable f μ := (osc_int B τ a l (2^k)).integral_prod_left
  have hm := mean_lower B hB hs a l _ hy
  have hc := (contrast_range ht).1
  have hg : Integrable (fun ω => contrast t/32 + Dᶜ.indicator (fun _ => (1:ℝ)) ω) μ :=
    (integrable_const _).add ((integrable_const _).indicator hD.compl)
  have hle : ∀ ω, f ω ≤ contrast t/32 + Dᶜ.indicator (fun _ => (1:ℝ)) ω := by
    intro ω
    by_cases hd : ω ∈ D
    · rw [indicator_of_not_mem (show ω ∉ Dᶜ from fun h' => h' hd),add_zero]
      refine (mean_det B τ a l k ω).trans (le_trans ?_ hr)
      change (matrix τ a l (B.path ω)).det ≤ r at hd
      gcongr
    · rw [indicator_of_mem (mem_compl hd)]
      exact (mean_le B τ a l _ ω).trans (le_add_of_nonneg_left (by positivity))
  have h := hm.trans (integral_mono hi hg hle)
  rw [integral_add (integrable_const _) ((integrable_const _).indicator hD.compl),
    integral_indicator hD.compl,setIntegral_const,integral_const,measureReal_def,
    measure_univ,ENNReal.toReal_one,one_smul,smul_eq_mul,mul_one] at h
  have e := measureReal_add_measureReal_compl (μ := μ) hD
  have hu : μ.real univ = 1 := by simp [measureReal_def]
  have he : μ.real D ≤ 1-contrast t/32 := by linarith
  exact (ENNReal.ofReal_toReal (measure_ne_top μ D)).symm.trans_le (ENNReal.ofReal_le_ofReal he)

/-- No cut-off on the angle l or on the absolute winding index. For each
fixed positive t, the RHS is exponentially small in 2^k. -/
theorem det_tail (hB : BridgeLaw B) {t : ℝ} (ht : 0 < t) (k : ℕ) (a l : ℝ) :
    μ (smallDet B t a l (contrast t/(64*8^k))) ≤
      ENNReal.ofReal (1-contrast t/32) ^ (2^k) := by
  apply det_iterate B hB k
  intro b m
  have h₂ : 0 < (2:ℝ)^k := by positivity
  have hy : t ≤ t/2^k * (2^k)^2 := by
    rw [sq,← mul_assoc,div_mul_cancel₀ _ h₂.ne']
    exact le_mul_of_one_le_right ht.le (one_le_pow₀ (by norm_num))
  apply rare B hB ht (by positivity) k hy
  apply le_of_eq
  rw [show (8:ℝ)^k = 4^k*2^k by rw [← mul_pow]; norm_num]
  field_simp
  ring

theorem wiener_det_tail (A : Wiener μ) {t : ℝ} (ht : 0 < t) (k : ℕ) (a l : ℝ) :
    μ {ω | (matrix t a l (fluctuation A ω)).det ≤ contrast t/(64*8^k)} ≤
      ENNReal.ofReal (1-contrast t/32) ^ (2^k) :=
  det_tail _ (pinned_law A) ht k a l

end Sew

end Lift
end Vision
end BridgeSpectrum

