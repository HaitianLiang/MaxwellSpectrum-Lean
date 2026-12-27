import PulseDilation

/-! Local second moments and the contraction estimate with no contribution from points beyond the given radius. -/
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

def pulseBall (n : ℕ) (R : ℝ) := (exterior n R)ᶜ

def pulseMass (hn : 3 ≤ n) (T R : ℝ) (f : Full n → ℝ) (c : ℝ) :=
  ∫ z in pulseBall n R, (f z.val-c)^2 ∂maxwellMeasure hn T

theorem pulseBall_meas (n : ℕ) (R : ℝ) : MeasurableSet (pulseBall n R) :=
  (exterior_meas _ _).compl

theorem pulseBall_mem {R : ℝ} {z : State n} : z ∈ pulseBall n R ↔ ‖z.val.2‖ < R :=
  by simp [pulseBall,exterior]

theorem pulseMass_nn (hn : 3 ≤ n) (T R : ℝ) (f : Full n → ℝ) (c : ℝ) :
    0 ≤ pulseMass hn T R f c := integral_nonneg fun _ => sq_nonneg _

theorem pulseMass_int (hn : 3 ≤ n) {T : ℝ} (ht : 0 < T) {f : Full n → ℝ}
    (hf : testClass f) (c : ℝ) :
    Integrable (fun z : State n => (f z.val-c)^2) (maxwellMeasure hn T) := by
  haveI := maxwell_probability hn ht
  have h : MemLp (fun z : State n => f z.val) 2 (maxwellMeasure hn T) := entry_mem hn ht hf none
  exact (h.sub (memLp_const c)).integrable_sq

theorem pulseMass_eq (hn : 3 ≤ n) {T : ℝ} (ht : 0 < T) {f : Full n → ℝ}
    (hf : testClass f) (c R : ℝ) :
    ENNReal.ofReal (pulseMass hn T R f c) =
      ∫⁻ z in pulseBall n R, ENNReal.ofReal ((f z.val-c)^2) ∂maxwellMeasure hn T :=
  ofReal_integral_eq_lintegral_ofReal (pulseMass_int hn ht hf c).restrict
    (ae_of_all _ fun _ => sq_nonneg _)

def pulseShell (n : ℕ) (R : ℝ) := exterior n 1 ∩ pulseBall n R

theorem pulseShell_meas (n : ℕ) (R : ℝ) : MeasurableSet (pulseShell n R) :=
  (exterior_meas _ _).inter (pulseBall_meas _ _)

theorem pulse_shell_contracted (hn : 3 ≤ n) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, ∀ f, testClass f → ∀ c R S : ℝ, driftScale T * R ≤ S →
      (∫⁻ z in pulseShell n R, ENNReal.ofReal ((f (shrinkPoint (driftScale T) z.val)-c)^2)
        ∂maxwellMeasure hn T) ≤ ENNReal.ofReal (exp (-(1/2)/T)) * ENNReal.ofReal (pulseMass hn T S f c) := by
  filter_upwards [pulse_dilate_small hn,short_time_speed (n := n) (by norm_num : (0:ℝ)<1/2)]
    with T h ht
  intro f hf c R S hs
  let g := fun z : Full n => ENNReal.ofReal ((f z-c)^2)
  let G := (driftRegion n S).indicator g
  have hm : Measurable G := (((full_test_meas hn hf).sub_const c).pow_const (2:ℕ)).ennreal_ofReal.indicator
    (driftRegion_meas n S)
  have hh (z : State n) : G z.val = (pulseBall n S).indicator (fun z => g z.val) z := by
    have he : z.val ∈ driftRegion n S ↔ z ∈ pulseBall n S := by
      simp [driftRegion,mem_ball,pulseBall_mem]
    unfold G
    by_cases hx : z ∈ pulseBall n S
    · rw [Set.indicator_of_mem (he.mpr hx),Set.indicator_of_mem hx]
    rw [Set.indicator_of_not_mem (mt he.mp hx),Set.indicator_of_not_mem hx]
  have hd := h G hm
  simp_rw [hh] at hd
  rw [lintegral_indicator (pulseBall_meas n S)] at hd
  rw [pulseMass_eq hn ht.1 hf]
  refine le_trans ?_ hd
  refine le_trans ?_ (lintegral_mono' (Measure.restrict_mono
    (show pulseShell n R ⊆ exterior n 1 from fun _ hz => hz.1) le_rfl) le_rfl)
  apply setLIntegral_mono' (pulseShell_meas _ _)
  intro z hz
  have ha := (driftScale_bounds ht.1 ht.2.1).1
  have hx : shrinkPoint (driftScale T) z.val ∈ driftRegion n S := by
    change driftScale T • z.val.2 ∈ ball 0 S
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos ha]
    exact (mul_lt_mul_of_pos_left (pulseBall_mem.mp hz.2) ha).trans_le hs
  unfold G
  rw [Set.indicator_of_mem hx]

end Roots
end MaxwellNetwork
