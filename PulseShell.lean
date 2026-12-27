import PulseTruncate

/-! Exponential contraction bounds for every annulus, with arbitrary centering and without imposing a support radius. -/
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

def pulseAnnulus (hn : 3 ≤ n) (T R : ℝ) (f : Full n → ℝ) (c : ℝ) :=
  ∫ z in pulseShell n R, (f z.val-c)^2 ∂maxwellMeasure hn T

def pulseChange (hn : 3 ≤ n) (T R : ℝ) (f : Full n → ℝ) :=
  ∫⁻ z in pulseShell n R, ENNReal.ofReal ((f z.val-f (shrinkPoint (driftScale T) z.val))^2)
    ∂maxwellMeasure hn T

theorem pulseChange_le (hn : 3 ≤ n) (T R : ℝ) (f : Full n → ℝ) :
    pulseChange hn T R f ≤ pulseRadial hn T R f := by
  rw [pulseChange,← lintegral_indicator (pulseShell_meas n R)]
  apply lintegral_mono
  intro z
  by_cases hz : z ∈ pulseShell n R
  · have hm : z.val ∈ driftRegion n R := by
      change z.val.2 ∈ ball 0 R
      rw [mem_ball,dist_zero_right]
      exact pulseBall_mem.mp hz.2
    simp only [Set.indicator_of_mem hz,Set.indicator_of_mem hm,pulseDiff,shrinkPoint,
      one_smul,Prod.mk.eta,le_refl]
  simp [hz]

theorem pulse_annulus (hn : 3 ≤ n) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, ∀ f, testClass f → ∀ c R S D : ℝ, driftScale T * R ≤ S →
      0 ≤ D → pulseChange hn T R f ≤ ENNReal.ofReal D →
      pulseAnnulus hn T R f c ≤ 2*D + 2*(exp (-(1/2)/T) * pulseMass hn T S f c) := by
  filter_upwards [self_mem_nhdsWithin,pulse_shell_contracted hn] with T ht hC
  have ht' : 0 < T := ht
  intro f hf c R S D hs hD hd
  let F (z : State n) := f z.val
  let G (z : State n) := f (shrinkPoint (driftScale T) z.val)
  have hF : Measurable F := (full_test_meas hn hf).comp measurable_subtype_coe
  have hG : Measurable G := ((full_test_meas hn hf).comp (pulse_shrink_meas _)).comp measurable_subtype_coe
  have h := lintegral_mono (μ := (maxwellMeasure hn T).restrict (pulseShell n R))
    fun z => wind_triangle (F z) (G z) c
  rw [lintegral_add_left (measurable_const.mul (((hF.sub hG).pow_const (2:ℕ)).ennreal_ofReal)),
    lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞) ≠ ⊤),
    lintegral_const_mul' _ _ (by norm_num : (2:ℝ≥0∞) ≠ ⊤)] at h
  have hm := pulseMass_nn hn T S f c
  rw [pulseAnnulus,← ENNReal.ofReal_le_ofReal_iff (by positivity),
    ofReal_integral_eq_lintegral_ofReal (pulseMass_int hn ht' hf c).restrict (ae_of_all _ fun _ => sq_nonneg _),
    ENNReal.ofReal_add (by positivity) (by positivity)]
  simp only [ENNReal.ofReal_mul (show (0:ℝ) ≤ 2 by norm_num),ENNReal.ofReal_ofNat,
    ENNReal.ofReal_mul (exp_pos _).le]
  exact h.trans (add_le_add (mul_le_mul_left' hd _) (mul_le_mul_left' (hC f hf c R S hs) _))

theorem pulse_mass_split (hn : 3 ≤ n) {T : ℝ} (ht : 0 < T) {f : Full n → ℝ}
    (hf : testClass f) (c R : ℝ) :
    pulseMass hn T R f c ≤ pulseMass hn T 1 f c + pulseAnnulus hn T R f c := by
  have hi := pulseMass_int hn ht hf c
  rw [pulseMass,pulseMass,pulseAnnulus,← integral_indicator (pulseBall_meas n R),
    ← integral_indicator (pulseBall_meas n 1),← integral_indicator (pulseShell_meas n R),
    ← integral_add (hi.indicator (pulseBall_meas _ _)) (hi.indicator (pulseShell_meas _ _))]
  refine integral_mono (hi.indicator (pulseBall_meas _ _)) ((hi.indicator
    (pulseBall_meas _ _)).add (hi.indicator (pulseShell_meas _ _))) fun z => ?_
  simp only [Set.indicator,pulseBall,pulseShell,Set.mem_inter_iff,Set.mem_compl_iff]
  split_ifs <;> first | linarith [sq_nonneg (f z.val-c)] | (simp only [Set.mem_compl_iff,Set.mem_inter_iff] at *; tauto)

end Roots
end MaxwellNetwork
