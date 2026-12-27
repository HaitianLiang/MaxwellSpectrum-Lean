import WindGradient

/-! A horizontal two-point inequality on every pair of clouds, with the exact exponential toll and a dimension-only moment. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


def windRun (hn : 3 ≤ n) (t : ℝ) (i j : Fin n) (f : Torus n → ℝ) (p : WindPair n) (s : ℝ) :=
  windSpeed (windTurn (spin s) p).2 * windFee hn f (project (windPath t i j p s))

def windPoint (t : ℝ) (i : Fin n) (x : Coord n) := project (offset t x + halfRay i)

def windDiff (f : Torus n → ℝ) (a b : Torus n) := ENNReal.ofReal ((f a - f b)^2)

theorem windPoint_meas (t : ℝ) (i : Fin n) : Measurable (windPoint t i) :=
  project_meas.comp ((offset_meas _).add_const _)

theorem windRun_meas (hn : 3 ≤ n) (t : ℝ) (i j : Fin n) {f : Torus n → ℝ} (hf : WindSmooth f) :
    Measurable (Function.uncurry (windRun hn t i j f)) := by
  have h : Measurable (fun p : WindPair n × ℝ => windTurn (spin p.2) p.1) :=
    by unfold windTurn spin; fun_prop
  have hm : Measurable (fun p : WindPair n × ℝ => windPath t i j p.1 p.2) :=
    ((offset_meas _).comp h.fst).add (show Measurable (fun p : WindPair n × ℝ => route i j p.2)
      by unfold route; fun_prop)
  exact (windSpeed_meas.comp h.snd).mul ((windFee_meas hn hf).comp (project_meas.comp hm))

theorem wind_jump (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t) (hu : t ≤ 1)
    (i j : Fin n) {f : Torus n → ℝ} (hf : WindSmooth f) (p : WindPair n) :
    windDiff f (windPoint t i p.1) (windPoint t j p.2) ≤
      3 * ∫⁻ s in Set.Icc (0:ℝ) 1, windRun hn t i j f p s := by
  let z := windPath t i j p
  let A (s : ℝ) := windVelocity t i j (windTurn (spin s) p).2
  let v (s : ℝ) := fderiv ℝ (f ∘ project) (z s) (A s)
  let F (s : ℝ) := f (project (z s))
  have hh : ContDiff ℝ 1 (f ∘ project) := hf
  have hz (s) : HasDerivAt z (A s) s := windPath_deriv t i j p s
  have hc : Continuous z := continuous_iff_continuousAt.mpr (fun s => (hz s).continuousAt)
  have hA : Continuous A := by
    have h : Continuous (offset (n := n) t) := by unfold offset center; fun_prop
    unfold A windVelocity spin windTurn
    simp only
    fun_prop
  have hv : Continuous v := ((hh.continuous_fderiv le_rfl).comp hc).clm_apply hA
  have hd (s) : HasDerivAt F (v s) s :=
    (hh.differentiable le_rfl _).hasFDerivAt.comp_hasDerivAt s (hz s)
  have h := unit_jump hd hv (F 0) (F 1)
  simp only [sub_self,zero_pow (by decide : 2 ≠ 0),add_zero,zero_add] at h
  have h' := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat,
    ofReal_integral_eq_lintegral_ofReal ((hv.pow 2).integrableOn_Icc) (ae_of_all _ fun _ => sq_nonneg _)] at h'
  change ENNReal.ofReal ((f (project (z 0))-f (project (z 1)))^2) ≤ _ at h'
  simp only [z,windPath_initial,windPath_final] at h'
  refine h'.trans (mul_le_mul_left' (lintegral_mono fun s => ?_) _)
  exact (wind_work hn hf (z s) (A s) (windVelocity_sum _ _ _ _)).trans
    (mul_le_mul_right' (windVelocity_budget ht hu i j _) _)

theorem wind_bridge (hn : 3 ≤ n) {T : ℝ} (ht : 0 < T) (hu : T/2 ≤ 1)
    (i j : Fin n) {f : Torus n → ℝ} (hf : WindSmooth f) :
    (∫⁻ p, windDiff f (windPoint (T/2) i p.1) (windPoint (T/2) j p.2) ∂windTwin n) ≤
      3 * (windMoment n * (windToll T i j *
        (windCloud (T/2) i (windFee hn f) + windCloud (T/2) j (windFee hn f)))) := by
  have hm := windRun_meas hn (T/2) i j hf
  refine (lintegral_mono (μ := windTwin n) (wind_jump hn (half_pos ht) hu i j hf)).trans ?_
  rw [lintegral_const_mul' _ _ (by norm_num),lintegral_lintegral_swap hm.aemeasurable]
  refine mul_le_mul_left' (le_trans (setLIntegral_mono' measurableSet_Icc
    (g := fun _ => windMoment n * (windToll T i j *
      (windCloud (T/2) i (windFee hn f) + windCloud (T/2) j (windFee hn f)))) ?_) (by simp)) _
  intro s hs
  let g (x : Coord n) := windFee hn f (project (offset (T/2) x + route i j s))
  have hg : Measurable g := (windFee_meas hn hf).comp
    (project_meas.comp ((offset_meas _).add_const _))
  exact (windTwin_split (spin_good hs) hg).le.trans
    (mul_le_mul_left' (wind_road_bound ht i j hs (windFee_meas hn hf)) _)

end Roots
end MaxwellNetwork
