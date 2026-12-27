import PulseBalance

/-! Near-unit coefficient of the exterior variance, yielding quantitative escape of almost all of the variance of a competing sequence. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity

theorem pulse_balance_precise (hn : 3 ≤ n) {T R ε : ℝ} (hε : 0 < ε) (ht : 0 < T)
    (hr : (maxwellMeasure hn T).real (exterior n R) * (1+1/ε) ≤ 1)
    {f : Full n → ℝ} (hf : testClass f) (c : ℝ) :
    physicalVariance hn T f ≤ pulseMass hn T R f c + (1+ε) * pulseLost hn T R f := by
  haveI := maxwell_probability hn ht
  let m := pulseMean hn T f
  let S := exterior n R
  let μ := maxwellMeasure hn T
  have h := pulse_balance hn ht hf c
  rw [← integral_add_compl (exterior_meas n R) (pulseMass_int hn ht hf c)] at h
  have he : (∫ z in S, (f z.val-c)^2 ∂μ) ≤
      (1+ε) * pulseLost hn T R f + μ.real S * ((1+1/ε)*(m-c)^2) := by
    have hi := (pulseMass_int hn ht hf m).integrableOn (s := S)
    have hh : (∫ z in S, (f z.val-c)^2 ∂μ) ≤
        ∫ z in S, (1+ε)*(f z.val-m)^2 + (1+1/ε)*(m-c)^2 ∂μ :=
      integral_mono (pulseMass_int hn ht hf c).restrict
        ((hi.const_mul _).add (integrable_const _))
        (fun z => by
          dsimp
          apply le_of_mul_le_mul_left _ hε
          field_simp
          nlinarith only [sq_nonneg (ε*(f z.val-m)-(m-c))])
    rw [integral_add (hi.const_mul _) (integrable_const _),integral_const_mul,
      setIntegral_const,smul_eq_mul] at hh
    exact hh.trans (le_of_eq (by unfold pulseLost; unfold S μ m; ring))
  have ha := mul_le_mul_of_nonneg_right hr (sq_nonneg (m-c))
  change (∫ z in S, (f z.val-c)^2 ∂μ) + pulseMass hn T R f c =
    physicalVariance hn T f + (m-c)^2 at h
  change μ.real S * (1+1/ε) * (m-c)^2 ≤ _ at ha
  linarith only [h,he,ha]

theorem pulse_tail_all (hn : 3 ≤ n) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, ∀ R : ℝ, 1 ≤ R →
      (maxwellMeasure hn T).real (exterior n R) * (1+1/exp (-1/T)) ≤ 1 := by
  have hu := spatial_tail_decay hn zero_le_one (by norm_num : (1:ℝ) < (3/2)*1^2)
  filter_upwards [self_mem_nhdsWithin,hu.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/2))]
    with T ht h
  have ht' : 0 < T := ht
  haveI := maxwell_probability hn ht'
  intro R hr
  have hs : exterior n R ⊆ exterior n 1 := fun _ hz => hr.trans hz
  rw [neg_div,exp_neg,one_div,inv_inv]
  have hm := measureReal_mono (μ := maxwellMeasure hn T) hs
  have he : 1 ≤ exp (1/T) := one_le_exp (by positivity)
  apply le_trans (mul_le_mul_of_nonneg_right hm (by positivity))
  change exp (1/T) * (maxwellMeasure hn T).real (exterior n 1) ≤ 1/2 at h
  linarith only [h,mul_le_mul_of_nonneg_right he
    (show 0 ≤ (maxwellMeasure hn T).real (exterior n 1) from measureReal_nonneg)]

theorem pulse_global (hn : 3 ≤ n) {u : ℝ} (hu : 1/4 < u) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, ∀ f, testClass f → ∀ b : ℝ, 1 ≤ b →
      physicalVariance hn T f ≤ b^64 * (exp (u/T) * physicalEnergy hn T f) +
        (1+exp (-1/T)) * pulseLost hn T (pulseRadius T*b) f := by
  filter_upwards [self_mem_nhdsWithin,pulse_mass_global hn hu,pulse_tail_all hn] with T ht h h'
  have ht' : 0 < T := ht
  intro f hf b hb
  obtain ⟨c,hc⟩ := h f hf
  exact (pulse_balance_precise hn (exp_pos _) ht'
    (h' _ (one_le_mul_of_one_le_of_one_le (pulseRadius_large ht') hb)) hf c).trans
    (add_le_add (hc b hb) le_rfl)

end Roots
end MaxwellNetwork
