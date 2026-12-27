import PulseShell

/-! Localized energy for tests recentered before multiplying by the inner cutoff. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


def pulseInner (f : Full n → ℝ) (c : ℝ) (z : Full n) := cutoff 1 z * (f z-c)

theorem pulse_inner_test {f : Full n → ℝ} (hf : testClass f) (c : ℝ) :
    testClass (pulseInner f c) :=
  ⟨(cutoff_smooth n zero_lt_one).1.mul (hf.1.sub contDiff_const),
   2,by norm_num,fun _ hz => by rw [pulseInner,pulse_cut_zero hz,zero_mul]⟩

theorem pulse_inner_entry (hn : 3 ≤ n) {f : Full n → ℝ} (hf : testClass f) (c : ℝ)
    (x : State n) (u : Dir n) :
    component hn (pulseInner f c) x (some u) =
      (cutoff 1 x.val)*component hn f x (some u) + (f x.val-c)*component hn (cutoff 1) x (some u) := by
  have hd : DifferentiableAt ℝ (fun s => runField (liftState hn x.val) s u) 0 := by
    simp only [run_line]; fun_prop
  have ha : DifferentiableAt ℝ (fun s => f (curve hn x u s)) 0 :=
    (hf.1.differentiable (by simp) _).comp 0 hd
  have hb : DifferentiableAt ℝ (fun s => cutoff 1 (curve hn x u s)) 0 :=
    ((cutoff_smooth n zero_lt_one).1.differentiable (by simp) _).comp 0 hd
  have he : curve hn x u 0 = x.val := by
    rw [curve,run_line,zero_smul,add_zero,liftState_spec]
  have hh := deriv_mul hb (ha.sub_const c)
  simp only [deriv_sub_const,he] at hh
  simp only [component,pulseInner]
  rw [hh]
  ring

theorem pulse_inner_square (hn : 3 ≤ n) {f : Full n → ℝ} (hf : testClass f) (c : ℝ)
    (x : State n) (u : Dir n) {C : ℝ} (hc : ‖component hn (cutoff 1) x (some u)‖ ≤ C) :
    (component hn (pulseInner f c) x (some u))^2 ≤
      2*(component hn f x (some u))^2 +
        (2*C^2)*(pulseRing n).indicator (fun z => (f z.val-c)^2) x := by
  have h₁ : |cutoff 1 x.val| ≤ 1 := by
    rw [abs_le]
    unfold cutoff
    constructor <;> linarith [(spatialBump n).le_one (x := (1:ℝ) • x.val.2),
      (spatialBump n).nonneg (x := (1:ℝ) • x.val.2)]
  let A := (cutoff 1 x.val)*component hn f x (some u)
  let B := (f x.val-c)*component hn (cutoff 1) x (some u)
  have ha : A^2 ≤ (component hn f x (some u))^2 := by
    unfold A
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) ((sq_le_one_iff_abs_le_one _).mpr h₁)
  have hb : B^2 ≤ C^2*(pulseRing n).indicator (fun z => (f z.val-c)^2) x := by
    unfold B
    by_cases hx : x ∈ pulseRing n
    · rw [Set.indicator_of_mem hx,mul_pow,mul_comm]
      rw [Real.norm_eq_abs] at hc
      exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr (hc.trans (le_abs_self _))) (sq_nonneg _)
    simp [hx,pulse_cut_flat hn x u hx]
  rw [pulse_inner_entry hn hf c]
  change (A+B)^2 ≤ _
  linarith only [ha,hb,sq_nonneg (A-B)]

theorem pulse_inner_energy (hn : 3 ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 0 < T → ∀ f c, testClass f →
      physicalEnergy hn T (pulseInner f c) ≤ 2*physicalEnergy hn T f + C*pulseAnnulus hn T 2 f c := by
  obtain ⟨C,hC⟩ := cutoff_bound hn
  refine ⟨∑ _ : Dir n, 2*C^2, sum_nonneg fun _ _ => by positivity,?_⟩
  intro T ht f c hf
  let μ := maxwellMeasure hn T
  let F := (pulseRing n).indicator (fun z => (f z.val-c)^2)
  have hi : Integrable (fun z : State n => (f z.val-c)^2) μ :=
    pulseMass_int hn ht hf c
  have hF : Integrable F μ := hi.indicator (pulseRing_meas n)
  have he : (∫ z, F z ∂μ) = pulseAnnulus hn T 2 f c := integral_indicator (pulseRing_meas n)
  rw [physicalEnergy,physicalEnergy,mul_sum,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun u _ => ?_
  let g := fun z => (component hn f z (some u))^2
  let h := fun z => (component hn (pulseInner f c) z (some u))^2
  have hg : Integrable g μ := (entry_mem hn ht hf (some u)).integrable_sq
  have hh : Integrable h μ := (entry_mem hn ht (pulse_inner_test hf c) (some u)).integrable_sq
  change (∫ z, h z ∂μ) ≤ 2 * (∫ z, g z ∂μ) + (2*C^2)*pulseAnnulus hn T 2 f c
  rw [← he,← integral_const_mul,← integral_const_mul,← integral_add
    (hg.const_mul _) (hF.const_mul _)]
  exact integral_mono hh ((hg.const_mul _).add (hF.const_mul _)) fun z =>
    pulse_inner_square hn hf c z u (hC 1 (by norm_num) z _)

end Roots
end MaxwellNetwork
