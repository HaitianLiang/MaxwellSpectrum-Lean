import PulseRing

/-! A smooth exterior test and an explicit first-order estimate for its derivatives. The cutoff derivative is zero on the outer boundary as well. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


open scoped ContDiff

def pulseMask (f : Full n → ℝ) (z : Full n) := (1-cutoff 1 z)*f z

theorem pulse_mask_test {f : Full n → ℝ} (hf : testClass f) : testClass (pulseMask f) := by
  obtain ⟨R,hr,hR⟩ := hf.2
  refine ⟨(contDiff_const.sub (cutoff_smooth n zero_lt_one).1).mul hf.1,R,hr,?_⟩
  exact fun z hz => by rw [pulseMask,hR z hz,mul_zero]

theorem pulse_mask_zero (f : Full n → ℝ) {z : Full n} (hz : ‖z.2‖ < 1) : pulseMask f z = 0 := by
  rw [pulseMask,pulse_cut_one hz,sub_self,zero_mul]

theorem pulse_mask_same (f : Full n → ℝ) {z : Full n} (hz : 2 ≤ ‖z.2‖) : pulseMask f z = f z := by
  rw [pulseMask,pulse_cut_zero hz,sub_zero,one_mul]

theorem pulse_mask_mass (hn : 3 ≤ n) {T : ℝ} (ht : 0 < T) (hT : 2 ≤ pulseRadius T)
    {f : Full n → ℝ} (hf : testClass f) :
    pulseOuter hn T f ≤ secondMoment hn T (pulseMask f) := by
  have hi : Integrable (fun z : State n => (pulseMask f z.val)^2) (maxwellMeasure hn T) :=
    (entry_mem hn ht (pulse_mask_test hf) none).integrable_sq
  refine le_trans (le_of_eq ?_) (setIntegral_le_integral (s := exterior n (pulseRadius T)) hi
    (ae_of_all _ fun _ => sq_nonneg _))
  exact setIntegral_congr_fun (exterior_meas _ _) fun z hz => congrArg (· ^ 2)
    (pulse_mask_same f (hT.trans hz)).symm

theorem pulse_cut_flat (hn : 3 ≤ n) (x : State n) (u : Dir n) (hx : x ∉ pulseRing n) :
    component hn (cutoff 1) x (some u) = 0 := by
  by_cases ha : ‖x.val.2‖ < 1
  · exact pulse_cut_const hn ha u
  have hb : 2 ≤ ‖x.val.2‖ := by
    by_contra h
    exact hx ⟨le_of_not_gt ha,h⟩
  have he : curve hn x u 0 = x.val := by
    rw [curve,run_line,zero_smul,add_zero,liftState_spec]
  have h : IsLocalMin (fun s => cutoff 1 (curve hn x u s)) 0 := by
    refine Eventually.of_forall fun s => ?_
    simp only [he,pulse_cut_zero hb]
    exact (spatialBump n).nonneg
  exact h.deriv_eq_zero

theorem pulse_mask_entry (hn : 3 ≤ n) {f : Full n → ℝ} (hf : testClass f)
    (x : State n) (u : Dir n) :
    component hn (pulseMask f) x (some u) =
      (1-cutoff 1 x.val)*component hn f x (some u) - f x.val*component hn (cutoff 1) x (some u) := by
  have hd : DifferentiableAt ℝ (fun s => runField (liftState hn x.val) s u) 0 := by
    simp only [run_line]; fun_prop
  have ha : DifferentiableAt ℝ (fun s => f (curve hn x u s)) 0 :=
    (hf.1.differentiable (by simp) _).comp 0 hd
  have hb : DifferentiableAt ℝ (fun s => cutoff 1 (curve hn x u s)) 0 :=
    ((cutoff_smooth n zero_lt_one).1.differentiable (by simp) _).comp 0 hd
  have he : curve hn x u 0 = x.val := by
    rw [curve,run_line,zero_smul,add_zero,liftState_spec]
  have hh := deriv_mul (hb.const_sub (1:ℝ)) ha
  simp only [deriv_const_sub,he] at hh
  simp only [component,pulseMask]
  convert hh using 1
  ring

theorem pulse_mask_square (hn : 3 ≤ n) {f : Full n → ℝ} (hf : testClass f)
    (x : State n) (u : Dir n) {C : ℝ} (hc : ‖component hn (cutoff 1) x (some u)‖ ≤ C) :
    (component hn (pulseMask f) x (some u))^2 ≤
      2*(component hn f x (some u))^2 +
        (2*C^2)*(pulseRing n).indicator (fun z => (f z.val)^2) x := by
  have h₁ : |1-cutoff 1 x.val| ≤ 1 := by
    rw [abs_le]
    unfold cutoff
    constructor <;> linarith [(spatialBump n).le_one (x := (1:ℝ) • x.val.2),
      (spatialBump n).nonneg (x := (1:ℝ) • x.val.2)]
  let A := (1-cutoff 1 x.val)*component hn f x (some u)
  let B := f x.val*component hn (cutoff 1) x (some u)
  have ha : A^2 ≤ (component hn f x (some u))^2 := by
    unfold A
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) ((sq_le_one_iff_abs_le_one _).mpr h₁)
  have hb : B^2 ≤ C^2*(pulseRing n).indicator (fun z => (f z.val)^2) x := by
    unfold B
    by_cases hx : x ∈ pulseRing n
    · rw [Set.indicator_of_mem hx,mul_pow,mul_comm]
      rw [Real.norm_eq_abs] at hc
      exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr (hc.trans (le_abs_self _))) (sq_nonneg _)
    simp [hx,pulse_cut_flat hn x u hx]
  rw [pulse_mask_entry hn hf]
  change (A-B)^2 ≤ _
  linarith only [ha,hb,sq_nonneg (A+B)]

end Roots
end MaxwellNetwork
