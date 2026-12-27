import ArcSum

/-! Unconditional exterior bound and sharp logarithmic spectral asymptotics of the continuous Maxwell model. The only parameter restriction is n ≥ 3. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


theorem arc_absorb_exterior {t N C M E J : ℝ} (ht : 0 < t) (hn : 64*N*t ≤ 1/2) (hm : 0 ≤ M)
    (h : M ≤ 4*t*J) (hj : J ≤ N*(16*M)+16*((1+2*C)/t^6)*E) :
    M*t^5 ≤ 128*(1+2*C)*E := by
  have ha := h.trans (mul_le_mul_of_nonneg_left hj (show 0 ≤ 4*t by positivity))
  have hb := mul_le_mul_of_nonneg_right hn hm
  have hc : M ≤ 128*t*((1+2*C)/t^6)*E := by linarith only [ha,hb]
  refine (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ t^5)).trans_eq ?_
  field_simp;ring

theorem arc_exterior (hn : 3 ≤ n) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, ∀ f, testClass f → pulseExteriorTest f →
      secondMoment hn T f * (T/2)^5 ≤ 128*(1+2*arcCeiling n)*physicalEnergy hn T f := by
  have hh : Tendsto (fun T : ℝ => T/2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun T : ℝ => T) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).div_const 2
  have hs := hh.const_mul (angularRate n)
  have hN := hh.const_mul (64*(n:ℝ))
  rw [mul_zero] at hs hN
  filter_upwards [self_mem_nhdsWithin,pulse_radial_lower hn,hh.eventually (ge_mem_nhds zero_lt_one),
    hs.eventually (ge_mem_nhds zero_lt_one),hN.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/2))]
    with T ht hr hu hv hN'
  have ht' : 0 < T := ht
  have hv' : speed n (T/2) ≤ 1 := by rw [speed_linear (half_pos ht')]; exact hv
  intro f hf hz
  exact arc_absorb_exterior (half_pos ht') hN' (integral_nonneg fun _ => sq_nonneg _)
    (hr f hf hz) (arc_euler hn ht' hu hv' hf)

theorem arc_dirichlet (hn : 3 ≤ n) {v : ℝ} (hv : 0 < v) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, ExteriorDirichlet hn T v := by
  let K := 128*(1+2*arcCeiling n)
  have h := arc_exterior hn
  have he := (halfpower_decay 5 (neg_lt_zero.mpr hv)).const_mul K
  rw [mul_zero] at he
  filter_upwards [self_mem_nhdsWithin,h,he.eventually (ge_mem_nhds zero_lt_one)] with T ht hT hK
  have ht' : 0 < T := ht
  intro f hf hz
  have hE : 0 ≤ physicalEnergy hn T f := sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  change K*(exp (-v/T)/(T/2)^5) ≤ 1 at hK
  rw [neg_div,exp_neg,← mul_div_assoc,div_le_iff₀ (by positivity),one_mul,
    ← div_eq_mul_inv,div_le_iff₀ (exp_pos _)] at hK
  apply le_of_mul_le_mul_right _ (show 0 < (T/2)^5 by positivity)
  exact (hT f hf hz).trans ((mul_le_mul_of_nonneg_right hK hE).trans_eq (by ring))

theorem maxwell_continuous_spectrum (hn : 3 ≤ n) :
    (∀ᶠ T : ℝ in 𝓝[>] 0, 0 < physicalGap hn T ∧
      (∀ j : Fin n, 0 < j.val → lowValue (inclusion hn T) j.val = physicalGap hn T) ∧
      Module.finrank ℝ (weakSpace (inclusion hn T) (physicalGap hn T)) = n - 1) ∧
    Tendsto (fun T => T * log (physicalGap hn T)) (𝓝[>] 0) (𝓝 (-(1/4))) ∧
    ∀ j : ℝ → ℕ, (∀ᶠ T : ℝ in 𝓝[>] 0, 0 < j T ∧ j T < n) →
      Tendsto (fun T => T * log (lowValue (inclusion hn T) (j T))) (𝓝[>] 0) (𝓝 (-(1/4))) :=
  dirichlet_to_spectrum hn ⟨1/8,by norm_num,arc_dirichlet hn (by norm_num)⟩

end Roots
end MaxwellNetwork
