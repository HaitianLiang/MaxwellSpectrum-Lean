import PulseSpectrum

/-! An exact lift of a physical test after subtraction of a constant. The centered lift has zero total well score and does not increase horizontal energy. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


theorem pulse_center (hn : 3 ≤ n) {T r : ℝ} (ht : 0 < T) (hr : 0 < r)
    {f : Full n → ℝ} (hf : testClass f) :
    ∃ (y : formDomain hn T) (c : ℝ),
      total n (scoreMap hn ht r y.val) = 0 ∧
      energy (inclusion hn T) y ≤ physicalEnergy hn T f ∧
      physicalVariance hn T f ≤ ‖inclusion hn T y‖^2 ∧
      ⇑(inclusion hn T y) =ᵐ[maxwellMeasure hn T] (fun z => f z.val - c) := by
  obtain ⟨v,hv⟩ := core_representative hn ht hf
  obtain ⟨x,hx,he⟩ := relaxed_core hn (v := v) ⟨f,hf,hv⟩
  let e := constantMode hn ht
  let F := (total n).comp ((scoreMap hn ht r).toLinearMap.comp (formDomain hn T).subtype)
  have hp : 0 < F e := by
    have h (i : Fin n) : scoreMap hn ht r e.val i = massCoeff hn ht r :=
      (coordinates_apply hn ht r (unitMass hn ht) i).trans (mass_overlap hn ht r i)
    change 0 < ∑ i, scoreMap hn ht r e.val i
    simp_rw [h]
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact mul_pos (by exact_mod_cast (show 0 < n by omega)) (overlap_pos hn ht hr)
  let a := F x / F e
  refine ⟨x - a • e,a,?_,?_,?_,?_⟩
  · change F (x - a • e) = 0
    rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hp.ne',sub_self]
  · rw [sub_eq_add_neg,← neg_smul,add_constant_energy,← test_energy hn hv]
    exact he
  · rw [← test_variance hn ht hv]
    have hh : centeredCost hn ht v = centeredCost hn ht x.val := by
      unfold centeredCost
      rw [← hx]
      rfl
    rw [hh,cost_variance]
    exact variance_le_shift hn ht x a
  · have hh : ⇑(valueMap hn T v) =ᵐ[maxwellMeasure hn T] (fun z => f z.val) := hv none
    rw [map_sub,map_smul,hx,constant_value]
    filter_upwards [Lp.coeFn_sub (valueMap hn T v) (a • unitMass hn ht),
      Lp.coeFn_smul a (unitMass hn ht),unitMass_repr hn ht,hh] with z h₁ h₂ h₃ h₄
    rw [h₁,Pi.sub_apply,h₂,Pi.smul_apply,h₃,h₄,smul_eq_mul,mul_one]

def pulseSupport (T : ℝ) (f : Full n → ℝ) :=
  ∀ z, pulseRadius T / 2 ≤ ‖z.2‖ → f z = 0

theorem pulse_supported_tail (hn : 3 ≤ n) {T : ℝ} (ht : 0 < T)
    {f : Full n → ℝ} (hf : testClass f) (hs : pulseSupport T f) (c : ℝ)
    {y : formDomain hn T}
    (hy : ⇑(inclusion hn T y) =ᵐ[maxwellMeasure hn T] (fun z => f z.val-c)) :
    ‖pulseMap hn T (inclusion hn T y)‖^2 ≤
      exp (-(3/2)*1^2/T) * spatialFactor n * ‖inclusion hn T y‖^2 := by
  let R := pulseRadius T
  let μ := maxwellMeasure hn T
  let g (z : Full n) := ENNReal.ofReal ((f z-c)^2)
  have hg : Measurable g := (((full_test_meas hn hf).sub_const c).pow_const (2:ℕ)).ennreal_ofReal
  have hi : Integrable (fun z : State n => (f z.val-c)^2) μ :=
    ((Lp.memLp _).integrable_sq.congr (hy.mono fun z hz => congrArg (· ^2) hz))
  rw [pulseMap,pulseRestrict_eq _ _ hy,Pair.l2_square,
    integral_congr_ae (hy.mono fun z hz => congrArg (· ^2) hz)]
  have hh := contracted_tail hn ht zero_le_one hg
  have h₀ : (∫⁻ z in exterior n R, g z.val ∂μ) ≤
      (∫⁻ z in exterior n 1, g (shrinkPoint (1/2) z.val) ∂μ) := by
    refine le_trans ?_ (lintegral_mono' (Measure.restrict_mono
      (show exterior n R ⊆ exterior n 1 from fun _ hz => (pulseRadius_large ht).trans hz) le_rfl) le_rfl)
    refine setLIntegral_mono' (exterior_meas _ _) fun z hz => ?_
    have hR : R ≤ ‖z.val.2‖ := hz
    have hp : 1 ≤ R := pulseRadius_large ht
    have h₁ : f z.val = 0 := hs _ (by change R/2 ≤ _; linarith)
    have h₂ : f (shrinkPoint (1/2) z.val) = 0 := by
      apply hs
      change R/2 ≤ ‖(1/2:ℝ) • z.val.2‖
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
      linarith
    simp only [g,h₁,h₂,le_refl]
  have hp : 0 ≤ spatialFactor n := by unfold spatialFactor; positivity
  have hq : 0 ≤ (∫ z, (f z.val-c)^2 ∂μ) := integral_nonneg fun _ => sq_nonneg _
  change _ ≤ _ * ∫ z, (f z.val-c)^2 ∂μ
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),ENNReal.ofReal_mul (by positivity),
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _),
    ofReal_integral_eq_lintegral_ofReal hi.restrict (ae_of_all _ fun _ => sq_nonneg _)]
  exact h₀.trans hh

end Roots
end MaxwellNetwork
