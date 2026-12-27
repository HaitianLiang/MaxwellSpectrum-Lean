import PulseDecay

/-! The uniform exponential inverse moment follows by summing the dyadic layers. No independence between the spatial blocks will be needed. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


def pulseBeta := pulseRate/8 * pulseCut
theorem pulseBeta_pos : 0 < pulseBeta :=
  mul_pos (div_pos pulseRate_pos (by norm_num)) pulseCut_pos

def pulseGeom := exp (-(pulseRate/4))
theorem pulseGeom_range : 0 < pulseGeom ∧ pulseGeom < 1 :=
  ⟨exp_pos _,exp_lt_one_iff.mpr (by linarith [pulseRate_pos])⟩

def pulseConst := exp (pulseRate/8) + ∑' k : ℕ, pulseGeom ^ k

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (B : PinnedGaussian μ)
variable [IsProbabilityMeasure μ]

theorem pulse_moment (hB : BridgeLaw B) {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) (a l : ℝ) :
    (∫⁻ ω, ENNReal.ofReal (exp (pulseBeta*t*(matrix t a l (B.path ω)).det⁻¹)) ∂μ)
      ≤ ENNReal.ofReal pulseConst := by
  let r := fun k : ℕ => t*pulseCut/2^k
  let D := fun ω => (matrix t a l (B.path ω)).det
  let F := fun k : ℕ => (smallDet B t a l (r k)).indicator
    (fun _ => ENNReal.ofReal (exp (pulseRate/4*2^k)))
  have hF (k) : Measurable (F k) := measurable_const.indicator (small_meas B _ _ _ _)
  have hp := pulseCut_pos
  have hh := pulseRate_pos
  have hcol : ∀ᵐ ω ∂μ, ENNReal.ofReal (exp (pulseBeta*t*(D ω)⁻¹)) ≤
      ENNReal.ofReal (exp (pulseRate/8)) + ∑' k, F k ω := by
    filter_upwards [matrix_good B ht a l] with ω hw
    have hd : 0 < D ω := hw.2.2
    have hn : ∃ k, r k < D ω := by
      obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (t*pulseCut/D ω) (by norm_num : (1:ℝ) < 2)
      exact ⟨k,(div_lt_iff₀ (by positivity)).mpr (by rw [mul_comm (D ω)]; exact (div_lt_iff₀ hd).mp hk)⟩
    have hb : pulseBeta*t*(D ω)⁻¹ ≤ pulseRate/8*2^(Nat.find hn) := by
      have h := (div_lt_iff₀ (by positivity : 0 < (2:ℝ)^(Nat.find hn))).mp (Nat.find_spec hn)
      rw [← div_eq_mul_inv,div_le_iff₀ hd,pulseBeta]
      linarith only [mul_le_mul_of_nonneg_left h.le hh.le]
    cases he : Nat.find hn with
    | zero =>
      rw [he,pow_zero,mul_one] at hb
      exact le_trans (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr hb)) le_self_add
    | succ k =>
      have hs : ω ∈ smallDet B t a l (r k) :=
        not_lt.mp (Nat.find_min hn (by rw [he]; omega))
      refine le_trans ?_ (le_add_self : (∑' j, F j ω) ≤ _)
      refine le_trans ?_ (ENNReal.le_tsum (f := fun j => F j ω) k)
      unfold F
      rw [indicator_of_mem hs]
      rw [he,pow_succ] at hb
      exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by linarith))
  have hg := pulseGeom_range
  have hpiece (k : ℕ) : (∫⁻ ω, F k ω ∂μ) ≤ ENNReal.ofReal (pulseGeom^k) := by
    unfold F
    rw [lintegral_indicator_const (small_meas B _ _ _ _)]
    refine (mul_le_mul_left' (pulse_small B hB ht hu k a l) _).trans ?_
    rw [← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,pulseGeom,← Real.exp_nat_mul]
    have h : (k : ℝ) ≤ 2^k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
    exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr
      (by linarith only [mul_le_mul_of_nonneg_left h hh.le]))
  refine (lintegral_mono_ae hcol).trans ?_
  rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
    lintegral_tsum (fun k => (hF k).aemeasurable),pulseConst,
    ENNReal.ofReal_add (exp_pos _).le (tsum_nonneg (fun k => pow_nonneg hg.1.le k)),
    ENNReal.ofReal_tsum_of_nonneg (fun k => pow_nonneg hg.1.le k)
      (summable_geometric_of_lt_one hg.1.le hg.2)]
  exact add_le_add le_rfl (ENNReal.tsum_le_tsum hpiece)

end Roots
end MaxwellNetwork
