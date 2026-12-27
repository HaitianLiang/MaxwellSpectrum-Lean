import DriftWork

/-! Averaging short horizontal segments over spatial translations. No regularity of a selected control as a function of the angular base point is needed. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


open Metric

def driftJ (hn : 3 ≤ n) (f : Full n → ℝ) (t : ℝ) (y : Coord n) :=
  patchIntegral t (driftFee hn f) y

def driftDelta (f : Full n → ℝ) (z w : Cover n) :=
  ENNReal.ofReal ((f (quotientPoint z)-f (quotientPoint w))^2)

theorem drift_jump (hn : 3 ≤ n) {f : Full n → ℝ} (hf : testClass f) (z v : Cover n)
    (hv : ∀ s : ℝ, Steerable (z+s • v) v) :
    driftDelta f z (z+v) ≤ (3 * driftDim n) *
      ∫⁻ s in Set.Icc (0:ℝ) 1, driftFee hn f (quotientPoint (z+s • v)) := by
  let A (s : ℝ) := z+s • v
  let F := (f ∘ quotientPoint) ∘ A
  let g (s : ℝ) := fderiv ℝ (f ∘ quotientPoint) (A s) v
  have hc : Continuous A := by unfold A; fun_prop
  have hg : Continuous g := ((hf.1.continuous_fderiv (by simp)).comp hc).clm_apply continuous_const
  have hd (s) : HasDerivAt F (g s) s := by
    have h : HasDerivAt A v s := by unfold A; simpa using ((hasDerivAt_id' s).smul_const v).const_add z
    exact (hf.1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s h
  have hh := ENNReal.ofReal_le_ofReal (unit_jump hd hg (F 0) (F 1))
  simp only [sub_self,zero_pow (by decide : 2 ≠ 0),add_zero,zero_add] at hh
  rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat,
    ofReal_integral_eq_lintegral_ofReal ((hg.pow 2).integrableOn_Icc) (ae_of_all _ fun _ => sq_nonneg _)] at hh
  simp only [F,Function.comp_apply,A,zero_smul,one_smul,add_zero] at hh
  rw [mul_assoc,← lintegral_const_mul' _ _ (show driftDim n ≠ ⊤ by simp [driftDim])]
  exact hh.trans (mul_le_mul_left' (lintegral_mono fun s => drift_work hn hf _ _ (hv s)) _)

theorem drift_translate {t r : ℝ} {u : Space n} (hu : r + ‖u‖ ≤ t)
    {g : Space n → ℝ≥0∞} (_hg : Measurable g) :
    (∫⁻ q in ball 0 r, g (q+u)) ≤ ∫⁻ q in ball 0 t, g q := by
  conv_rhs => rw [← lintegral_indicator measurableSet_ball,
    ← lintegral_add_right_eq_self ((ball (0:Space n) t).indicator g) u]
  refine le_trans (setLIntegral_mono' measurableSet_ball (g := fun q =>
    (ball (0:Space n) t).indicator g (q+u)) fun q hq => ?_) (setLIntegral_le_lintegral _ _)
  exact (Set.indicator_of_mem (show q+u ∈ ball 0 t by
    rw [mem_ball,dist_zero_right] at hq ⊢
    exact (norm_add_le _ _).trans_lt (by linarith)) g).ge

def driftPair (f : Full n → ℝ) (r : ℝ) (z w : Cover n) :=
  ∫⁻ q in ball (0:Space n) r, driftDelta f (z.1,q+z.2) (w.1,q+w.2)

theorem drift_segment (hn : 3 ≤ n) {f : Full n → ℝ} (hf : testClass f) (z v : Cover n)
    {t r : ℝ} (hu : r + (‖z.2‖ + ‖v.2‖) ≤ t)
    (hv : ∀ (q : Space n) (s : ℝ), Steerable ((z.1,q+z.2)+s • v) v) :
    driftPair f r z (z+v) ≤ (3 * driftDim n) *
      ∫⁻ s in Set.Icc (0:ℝ) 1, driftJ hn f t (z.1+s • v.1) := by
  let F (q : Space n) (s : ℝ) := driftFee hn f (quotientPoint ((z.1,q+z.2)+s • v))
  have hm : Measurable (Function.uncurry F) := by
    have h : Measurable (fun p : Space n × ℝ => (z.1,p.1+z.2)+p.2 • v) := by fun_prop
    exact (driftFee_meas hn hf).comp ((project_meas.comp h.fst).prodMk h.snd)
  have hh := lintegral_mono (μ := volume.restrict (ball (0:Space n) r))
    (fun q => drift_jump hn hf (z.1,q+z.2) v (hv q))
  have he (q : Space n) : (z.1,q+z.2)+v = ((z+v).1,q+(z+v).2) := by
    ext <;> simp [add_assoc]
  simp_rw [he] at hh
  rw [lintegral_const_mul' _ _ (show 3 * driftDim n ≠ ⊤ from
    (ENNReal.mul_lt_top (by norm_num) (by simp [driftDim])).ne),
    lintegral_lintegral_swap hm.aemeasurable] at hh
  refine hh.trans (mul_le_mul_left' (setLIntegral_mono' measurableSet_Icc fun s hs => ?_) _)
  let g (q : Space n) := driftFee hn f (project (z.1+s • v.1),q)
  have hg : Measurable g := (driftFee_meas hn hf).comp (measurable_const.prodMk measurable_id)
  have h : r + ‖z.2+s • v.2‖ ≤ t := by
    have h' : ‖s • v.2‖ ≤ ‖v.2‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hs.2
    linarith [norm_add_le z.2 (s • v.2)]
  refine le_trans (le_of_eq ?_) (drift_translate h hg)
  refine lintegral_congr fun q => ?_
  simp [F,g,quotientPoint,add_assoc]

end Roots
end MaxwellNetwork
