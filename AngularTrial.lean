import FormTrial
import MatrixJets
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! A transition with variable angular width and derivative supported on the two angular layers. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology ContDiff
namespace BridgeSpectrum
namespace Vision
namespace Lift
namespace Trial
open Pair

open Sew.Regularity

def stepArg (r u : ℝ) := (r-sin (2*u))/(2*r)
def step (r : ℝ) (z : Pose) := smoothTransition (stepArg r z.2.2)
def thin (r : ℝ) := {z : Pose | |sin (2*z.2.2)| ≤ r}

theorem thin_meas (r : ℝ) : MeasurableSet (thin r) :=
  (isClosed_le (show Continuous (fun z : Pose => |sin (2*z.2.2)|) by fun_prop)
    continuous_const).measurableSet

theorem step_smooth (r : ℝ) : ContDiff ℝ ∞ (step r) := by
  have h : ContDiff ℝ ∞ (fun z : Pose => stepArg r z.2.2) := by
    have ht : ContDiff ℝ ∞ (fun z : Pose => z.2.2) := contDiff_snd.comp contDiff_snd
    exact (contDiff_const.sub (contDiff_const.mul ht).sin).div_const _
  exact smoothTransition.contDiff.comp h

theorem step_period (r : ℝ) (z : Pose) : step r (translate z) = step r z := by
  simp only [step,stepArg,translate,show 2*(z.2.2+π) = 2*z.2.2+2*π by ring,sin_add_two_pi]

theorem step_zero {r : ℝ} (hr : 0 < r) {z : Pose} (h : r ≤ sin (2*z.2.2)) : step r z = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (by positivity))

theorem step_one {r : ℝ} (hr : 0 < r) {z : Pose} (h : sin (2*z.2.2) ≤ -r) : step r z = 1 :=
  smoothTransition.one_of_one_le ((le_div_iff₀ (by positivity : 0 < 2*r)).mpr (by linarith))

theorem zero_off {r : ℝ} (hr : 0 < r) {z : Pose} (hz : z ∉ thin r) (i : Fin 2) :
    differentiate i (step r) z = 0 := by
  have hc : Continuous (fun y : Pose => sin (2*y.2.2)) := by fun_prop
  change ¬ |sin (2*z.2.2)| ≤ r at hz
  have he : ∃ c : ℝ, step r =ᶠ[𝓝 z] fun _ => c := by
    rcases lt_abs.mp (not_le.mp hz) with h|h
    · exact ⟨0,((hc.tendsto z).eventually (lt_mem_nhds h)).mono fun y hy => step_zero hr hy.le⟩
    · have h' : sin (2*z.2.2) < -r := by linarith
      exact ⟨1,((hc.tendsto z).eventually (gt_mem_nhds h')).mono fun y hy => step_one hr hy.le⟩
  obtain ⟨c,hc⟩ := he
  unfold differentiate
  rw [hc.fderiv_eq,fderiv_const_apply]; rfl

theorem step_formula {r : ℝ} (hr : 0 < r) (z : Pose) (i : Fin 2) :
    differentiate i (step r) z =
    deriv smoothTransition (stepArg r z.2.2) * ((-cos (2*z.2.2)/r) * θL (direction i z)) := by
  have h : HasDerivAt (stepArg r) (-cos (2*z.2.2)/r) (θL z) := by
    have hw := ((((hasDerivAt_id' (θL z)).const_mul 2).sin).const_sub r).div_const (2*r)
    convert hw using 1
    change -cos (2*θL z)/r = _
    field_simp
    ring
  have hs := (smoothTransition.contDiff (n := 1)).differentiable le_rfl (stepArg r (θL z))
  have he := hs.hasDerivAt.comp_hasFDerivAt z (h.comp_hasFDerivAt z θL.hasFDerivAt)
  change fderiv ℝ (smoothTransition ∘ (stepArg r ∘ θL)) z _ = _
  rw [he.fderiv]; rfl

theorem step_horizontal {r : ℝ} (hr : 0 < r) (z : Pose) : differentiate 0 (step r) z = 0 := by
  rw [step_formula hr,show θL (direction 0 z) = 0 by simp [θL,direction],mul_zero,mul_zero]

theorem universal_slope : ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → ∀ i z, ‖differentiate i (step r) z‖ ≤ C/r := by
  have hd := (smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn hd.continuousOn
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro r hr i z
  by_cases hz : z ∈ thin r
  · have hm : stepArg r z.2.2 ∈ Icc (0:ℝ) 1 := by
      obtain ⟨h₁,h₂⟩ := abs_le.mp (show |sin (2*z.2.2)| ≤ r from hz)
      exact ⟨div_nonneg (by linarith) (by positivity),(div_le_iff₀ (by positivity)).mpr (by linarith)⟩
    have hθ : ‖θL (direction i z)‖ ≤ 1 := by fin_cases i <;> simp [θL,direction]
    rw [step_formula hr,norm_mul,norm_mul,norm_div,norm_neg,Real.norm_of_nonneg hr.le]
    have he : ‖cos (2*z.2.2)‖ / r * ‖θL (direction i z)‖ ≤ 1/r :=
      (mul_le_of_le_one_right (by positivity) hθ).trans
        (div_le_div_of_nonneg_right (by rw [Real.norm_eq_abs]; exact abs_cos_le_one _) hr.le)
    exact (mul_le_mul ((hC _ hm).trans (le_max_left _ _)) he (by positivity) (le_max_right _ _)).trans
      (le_of_eq (by ring))
  · rw [zero_off hr hz,norm_zero]; positivity

end Trial
end Lift
end Vision
end BridgeSpectrum

