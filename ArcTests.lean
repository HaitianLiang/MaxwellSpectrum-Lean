import ArcUnfold

/-! Smooth spatially compact tests are stable under horizontal differentiation, translations, and smooth multipliers. -/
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
variable {f g : Full n → ℝ}

theorem arc_size_cont : ContDiff ℝ ∞ (fun z : Cover n => pulseSize z.2) := by
  unfold pulseSize spatialSq pointSq
  refine contDiff_const.add (ContDiff.sum fun i _ => ?_)
  have h : ContDiff ℝ ∞ (fun z : Cover n => z.2 i) :=
    (contDiff_apply ℝ Point i).comp contDiff_snd
  exact ((contDiff_fst.comp h).pow 2).add ((contDiff_snd.comp h).pow 2)

theorem arc_tangent (u : Dir n) : ContDiff ℝ ∞ (fun z => tangent z u) := by
  cases u with
  | inl i => exact contDiff_const
  | inr i =>
    refine contDiff_const.prodMk (contDiff_pi.mpr fun j => ?_)
    have h : ContDiff ℝ ∞ (fun z : Cover n => 2*π*z.1 j) := contDiff_const.mul
      ((contDiff_apply ℝ ℝ j).comp contDiff_fst)
    exact (contDiff_const.mul h.cos).prodMk (contDiff_const.mul h.sin)

theorem arc_flow_test (hn : 3 ≤ n) (hf : testClass f) (s : ℝ) (u : Dir n) :
    testClass (fun z => f (arcFlow hn s u z)) := by
  obtain ⟨hd,R,hr,h⟩ := hf
  refine ⟨?_,R+|s|,by positivity,fun z hz => h _ ?_⟩
  · simp only [Function.comp_def,arc_flow_lift,run_line]
    exact hd.comp (contDiff_id.add (contDiff_const.smul (arc_tangent u)))
  cases u with
  | inl i => exact show R ≤ ‖z.2‖ by linarith [abs_nonneg s]
  | inr i =>
    let v := field (0,axis i) (liftState hn z).1
    have hv : ‖s • v‖ ≤ |s| := by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg s) (field_bound _ _)
    change R ≤ ‖z.2+s • v‖
    have hh := norm_sub_le (z.2+s • v) (s • v)
    rw [add_sub_cancel_right] at hh; linarith

def arcD (hn : 3 ≤ n) (u : Dir n) (F : Full n → ℝ) (z : Full n) :=
  deriv (fun s => F (arcFlow hn s u z)) 0

theorem arc_D_lift (hn : 3 ≤ n) (hf : testClass f) (u : Dir n) (x : Cover n) :
    arcD hn u f (quotientPoint x) = fderiv ℝ (f ∘ quotientPoint) x (tangent x u) := by
  have h : HasDerivAt (fun s : ℝ => x+s • tangent x u) (tangent x u) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const (tangent x u)).const_add x)
  have hd := ((hf.1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 h).deriv
  simp only [arcD,arc_flow_lift,run_line]
  simpa only [Function.comp_def,zero_smul,add_zero] using hd

theorem arc_D_test (hn : 3 ≤ n) (hf : testClass f) (u : Dir n) : testClass (arcD hn u f) := by
  obtain ⟨R,hr,h⟩ := hf.2
  refine ⟨?_,R+1,by positivity,?_⟩
  · simp only [Function.comp_def,arc_D_lift hn hf]
    exact (hf.1.fderiv_right (by simp)).clm_apply (arc_tangent u)
  intro z hz
  rw [← liftState_spec hn z,arc_D_lift hn hf]
  exact entry_outside h _ (show R < ‖z.2‖ by linarith) (some u)

theorem arc_add_test (hf : testClass f) (hg : testClass g) : testClass (fun z => f z+g z) := by
  obtain ⟨hd,R,hr,h⟩ := hf
  obtain ⟨he,S,hs,k⟩ := hg
  refine ⟨hd.add he,max R S,lt_max_of_lt_left hr,fun z hz => ?_⟩
  simp only [h z (max_le_iff.mp hz).1,k z (max_le_iff.mp hz).2,zero_add]

theorem arc_times_test (hf : testClass f) (hg : ContDiff ℝ ∞ (g ∘ quotientPoint)) :
    testClass (fun z => g z*f z) := by
  obtain ⟨hd,R,hr,h⟩ := hf
  exact ⟨hg.mul hd,R,hr,fun z hz => by simp only [h z hz,mul_zero]⟩

theorem arc_const_test (c : ℝ) (hf : testClass f) : testClass (fun z => c*f z) :=
  arc_times_test hf contDiff_const

theorem arc_size_test (hf : testClass f) : testClass (fun z => pulseSize z.2*f z) :=
  arc_times_test hf arc_size_cont

theorem arc_test_int (hn : 3 ≤ n) {T : ℝ} (ht : 0 < T) (hf : testClass f) :
    Integrable (fun z : State n => f z.val) (maxwellMeasure hn T) := by
  haveI := maxwell_probability hn ht
  exact (entry_mem hn ht hf none).integrable (by norm_num)

end Roots
end MaxwellNetwork
