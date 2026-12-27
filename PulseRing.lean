import PulseExhaustion

/-! A fixed annulus costs less than any positive exponential power. Only the restriction outside the unit ball remains in the exterior Dirichlet problem. -/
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

def pulseRing (n : ℕ) := exterior n 1 \ exterior n 2
def pulseRingMass (hn : 3 ≤ n) (T : ℝ) (f : Full n → ℝ) :=
  ∫ z in pulseRing n, (f z.val)^2 ∂maxwellMeasure hn T

theorem pulseRing_meas (n : ℕ) : MeasurableSet (pulseRing n) :=
  (exterior_meas _ _).diff (exterior_meas _ _)

theorem pulse_ring_radial (hn : 3 ≤ n) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, ∀ f, testClass f →
      (∫⁻ z in pulseRing n,
        ENNReal.ofReal ((f z.val - f (shrinkPoint (driftScale T) z.val))^2) ∂maxwellMeasure hn T) ≤
          ENNReal.ofReal (exp (ε/T)) * ENNReal.ofReal (physicalEnergy hn T f) := by
  have hb := wind_absorb (pulseFixed_finite n) (show (0:ℝ≥0∞) < 1 by simp) (by simp)
    (64+2*spatialDim n) he
  filter_upwards [pulse_polynomial hn,hb,short_time_speed (n := n) (by norm_num : (0:ℝ) < 1/2)]
    with T h h' ht
  intro f hf
  have ht' := half_pos ht.1
  have hh := h _ ht' le_rfl f hf
  rw [pulseToll,div_self ht'.ne',← mul_assoc,← mul_assoc (pulseUnit n),
    ← mul_assoc (4:ℝ≥0∞),← mul_assoc (4:ℝ≥0∞)] at hh
  rw [one_mul,zero_div,exp_zero,ENNReal.ofReal_one,mul_one,pow_add] at h'
  have hp : 0 < ENNReal.ofReal (T/2) ^ 64 * driftVolume n T :=
    pos_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ (ENNReal.ofReal_pos.mpr ht').ne')
      (pow_ne_zero _ (ENNReal.ofReal_pos.mpr ht').ne'))
  have ha : pulseRadial hn T (1/(T/2)) f ≤
      ENNReal.ofReal (exp (ε/T)) * ENNReal.ofReal (physicalEnergy hn T f) := by
    refine drift_cancel_le hp (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
      (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)) (hh.trans ((mul_le_mul_right' h' _).trans ?_))
    rw [mul_assoc]
    exact le_rfl
  rw [← lintegral_indicator (pulseRing_meas n)]
  refine le_trans (lintegral_mono fun z => ?_) ha
  by_cases hz : z ∈ pulseRing n
  · have hm : z.val ∈ driftRegion n (1/(T/2)) := by
      have hh' : ‖z.val.2‖ < 2 := not_le.mp hz.2
      change z.val.2 ∈ ball 0 _
      rw [mem_ball,dist_zero_right]
      exact hh'.trans_le ((le_div_iff₀ ht').mpr (by linarith [ht.2.1]))
    simp only [Set.indicator_of_mem hz,Set.indicator_of_mem hm,pulseDiff,shrinkPoint,one_smul,Prod.mk.eta,le_refl]
  simp [hz]

theorem pulse_ring_mass (hn : 3 ≤ n) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, ∀ f, testClass f →
      pulseRingMass hn T f ≤ 2*(exp (ε/T)*physicalEnergy hn T f) +
        2*(exp (-(1/2)/T)*secondMoment hn T f) := by
  filter_upwards [self_mem_nhdsWithin,pulse_ring_radial hn he,pulse_contract_small hn] with T ht hR hC
  intro f hf
  have ht' : 0 < T := ht
  let F (z : State n) := f z.val
  let G (z : State n) := f (shrinkPoint (driftScale T) z.val)
  have hF : Measurable F := (full_test_meas hn hf).comp measurable_subtype_coe
  have hG : Measurable G := ((full_test_meas hn hf).comp (pulse_shrink_meas _)).comp measurable_subtype_coe
  have h := lintegral_mono (μ := (maxwellMeasure hn T).restrict (pulseRing n))
    fun z => wind_triangle (F z) (G z) 0
  simp only [sub_zero] at h
  rw [lintegral_add_left (measurable_const.mul (((hF.sub hG).pow_const (2:ℕ)).ennreal_ofReal)),
    lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞) ≠ ⊤),
    lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞) ≠ ⊤)] at h
  have hm : 0 ≤ secondMoment hn T f := integral_nonneg fun _ => sq_nonneg _
  have hg : 0 ≤ physicalEnergy hn T f := sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have hi : Integrable (fun z : State n => (f z.val)^2) (maxwellMeasure hn T) :=
    (entry_mem hn ht' hf none).integrable_sq
  rw [pulseRingMass,← ENNReal.ofReal_le_ofReal_iff (by positivity),
    ofReal_integral_eq_lintegral_ofReal hi.restrict (ae_of_all _ fun _ => sq_nonneg _),
    ENNReal.ofReal_add (by positivity) (by positivity)]
  simp only [ENNReal.ofReal_mul (show (0:ℝ) ≤ 2 by norm_num),ENNReal.ofReal_ofNat,
    ENNReal.ofReal_mul (exp_pos _).le]
  exact h.trans (add_le_add (mul_le_mul_left' (hR f hf) _) (mul_le_mul_left' ((lintegral_mono'
    (Measure.restrict_mono (show pulseRing n ⊆ exterior n 1 from fun _ hz => hz.1) le_rfl)
    le_rfl).trans (hC f hf)) _))

end Roots
end MaxwellNetwork
