import NormalLaw

/-! Joint estimate in coordinates measured in standard deviations. The
translation cost is one on the diagonal and exp(distance²/8) off it. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal RealInnerProductSpace
namespace MaxwellNetwork.Roots
open BridgeSpectrum
variable {n : ℕ}
namespace Angular
variable {d : ℕ}

def path (a b : Coord d) (p : WindPair d) (s : ℝ) := (windTurn (spin s) p).1 + segment a b s
def vel (a b x : Coord d) := (π/2) • x + (b-a)
theorem path_deriv (a b : Coord d) (p : WindPair d) (s : ℝ) :
    HasDerivAt (path a b p) (vel a b (windTurn (spin s) p).2) s := by
  have hs : HasDerivAt spin (π/2) s := by
    simpa [spin] using (hasDerivAt_id' s).const_mul (π/2)
  have hr : HasDerivAt (segment a b) (b-a) s := by
    unfold segment
    simpa using ((hasDerivAt_id' s).smul_const (b-a)).const_add a
  unfold path vel windTurn
  simp only
  convert ((hs.cos.smul_const p.1).add (hs.sin.smul_const p.2)).add hr using 1
  module

theorem velocity (a b x : Coord d) {T R : ℝ} (ht : 0 < T) (hu : T ≤ 1)
    (hr : 0 ≤ R) (he : lengthSq (b-a)/8 ≤ R/T) :
    ENNReal.ofReal ((T/4)*lengthSq (vel a b x)) ≤ ENNReal.ofReal (1+2*R) * windSpeed x := by
  have hx : 0 ≤ lengthSq x := sum_nonneg fun _ _ => sq_nonneg _
  have hv : lengthSq (vel a b x) ≤ 2*(π/2)^2*lengthSq x + 2*lengthSq (b-a) := by
    unfold lengthSq
    rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun k _ => ?_
    simp only [vel,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    nlinarith [sq_nonneg ((π/2)*x k - (b-a) k)]
  have hh := (le_div_iff₀ ht).mp he
  rw [windSpeed,← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h : 0 ≤ (π/2)^2*lengthSq x := by positivity
  have h' : 0 ≤ 2*R*((2*(π/2)^2+2)*(1+lengthSq x)-2) :=
    mul_nonneg (by positivity) (by nlinarith [sq_nonneg (π/2)])
  nlinarith only [mul_le_mul_of_nonneg_left hv ht.le,hh,h,h',hx,
    mul_le_mul_of_nonneg_right hu h,sq_nonneg (π/2)]

def run (a b : Coord d) (g : Coord d → ℝ≥0∞) (p : WindPair d) (s : ℝ) :=
  windSpeed (windTurn (spin s) p).2 * g (path a b p s)

variable {T R : ℝ} {f : Coord d → ℝ} {g : Coord d → ℝ≥0∞} {a b : Coord d}
theorem jump (ht : 0 < T) (hu : T ≤ 1) (hr : 0 ≤ R) (he : lengthSq (b-a)/8 ≤ R/T)
    (hf : ContDiff ℝ 1 f)
    (hgrad : ∀ z v, ENNReal.ofReal ((fderiv ℝ f z v)^2) ≤
      ENNReal.ofReal ((T/4)*lengthSq v) * g z) (p : WindPair d) :
    ENNReal.ofReal ((f (p.1+a) - f (p.2+b))^2) ≤
      3 * (ENNReal.ofReal (1+2*R) * ∫⁻ s in Set.Icc (0:ℝ) 1, run a b g p s) := by
  let z := path a b p
  let A (s : ℝ) := vel a b (windTurn (spin s) p).2
  let v (s : ℝ) := fderiv ℝ f (z s) (A s)
  let F (s : ℝ) := f (z s)
  have hz (s) : HasDerivAt z (A s) s := path_deriv a b p s
  have hc : Continuous z := continuous_iff_continuousAt.mpr (fun s => (hz s).continuousAt)
  have hA : Continuous A := by unfold A vel spin windTurn; fun_prop
  have hv : Continuous v := ((hf.continuous_fderiv le_rfl).comp hc).clm_apply hA
  have hd (s) : HasDerivAt F (v s) s :=
    (hf.differentiable le_rfl _).hasFDerivAt.comp_hasDerivAt s (hz s)
  have h := unit_jump hd hv (F 0) (F 1)
  simp only [sub_self,zero_pow (by decide : 2 ≠ 0),add_zero,zero_add] at h
  have h' := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat,
    ofReal_integral_eq_lintegral_ofReal ((hv.pow 2).integrableOn_Icc) (ae_of_all _ fun _ => sq_nonneg _)] at h'

  have h0 : F 0 = f (p.1+a) := by simp [F,z,path,windTurn,segment,spin]
  have h1 : F 1 = f (p.2+b) := by simp [F,z,path,windTurn,segment,spin]
  rw [h0,h1] at h'
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine h'.trans (mul_le_mul_left' (lintegral_mono fun s => ?_) _)
  unfold run
  rw [← mul_assoc]
  exact (hgrad (z s) (A s)).trans (mul_le_mul_right' (velocity a b _ ht hu hr he) _)

theorem crossing (ht : 0 < T) (hu : T ≤ 1) (hr : 0 ≤ R) (he : lengthSq (b-a)/8 ≤ R/T)
    (hf : ContDiff ℝ 1 f) (hg : Measurable g)
    (hgrad : ∀ z v, ENNReal.ofReal ((fderiv ℝ f z v)^2) ≤
      ENNReal.ofReal ((T/4)*lengthSq v) * g z) :
    (∫⁻ p, ENNReal.ofReal ((f (p.1+a) - f (p.2+b))^2) ∂twin d) ≤
      3 * (ENNReal.ofReal (1+2*R) * (speedIntegral d *
        (ENNReal.ofReal (exp (lengthSq (b-a)/8)) *
          ((∫⁻ x, g (x+a) ∂vectorLaw d) + ∫⁻ x, g (x+b) ∂vectorLaw d)))) := by
  have hm : Measurable (Function.uncurry (run a b g)) := by
    have h : Measurable (fun p : WindPair d × ℝ => windTurn (spin p.2) p.1) :=
      by unfold windTurn spin; fun_prop
    exact (windSpeed_meas.comp h.snd).mul
      (hg.comp (h.fst.add (show Measurable (fun p : WindPair d × ℝ => segment a b p.2)
        by unfold segment; fun_prop)))
  refine (lintegral_mono (μ := twin d) (jump ht hu hr he hf hgrad)).trans ?_
  rw [lintegral_const_mul' _ _ (by norm_num),lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_lintegral_swap hm.aemeasurable]
  refine mul_le_mul_left' (mul_le_mul_left' (le_trans (setLIntegral_mono' measurableSet_Icc
    (g := fun _ => speedIntegral d * (ENNReal.ofReal (exp (lengthSq (b-a)/8)) *
      ((∫⁻ x, g (x+a) ∂vectorLaw d) + ∫⁻ x, g (x+b) ∂vectorLaw d))) ?_) (by simp)) _) _
  intro s hs
  have hx : Measurable (fun x => g (x + segment a b s)) := hg.comp (measurable_id.add_const _)
  exact (twin_split (spin_good hs) hx).le.trans (mul_le_mul_left' (translate_bound a b hs hg) _)
end Angular
end MaxwellNetwork.Roots
