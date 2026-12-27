import MoveChain

/-! Local uniform translations from four horizontal motions. No spatial derivative in the missing direction is used. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
namespace Trial
open Pair
open Sew Sew.Regularity
open scoped ENNReal

open Metric

def legOne (w : Pose) (h θ : ℝ) :=
  (w.1*sin (θ+h)-w.2.1*cos (θ+h))/sin h

def legTwo (w : Pose) (h θ : ℝ) :=
  (w.2.1*cos (θ-h)-w.1*sin (θ-h))/sin h

def cascade (w : Pose) (h : ℝ) :=
  steer 1 (fun _ => w.2.2-h) 1 ∘
    (steer 0 (legTwo w h) 1 ∘ (steer 1 (fun _ => h) 1 ∘ (steer 0 (legOne w h) 1 ∘ id)))

theorem cascade_eq (w : Pose) {h : ℝ} (hh : sin h ≠ 0) : cascade w h = fun x => x+w := by
  funext x
  have ha : legOne w h x.2.2 = forward x (x+w) h := by simp [legOne,forward]
  have hb : legTwo w h (x.2.2+h) = lateral x (x+w) h := by simp [legTwo,lateral]
  have hc : w.2.2-h = (x+w).2.2-(x.2.2+h) := by simp
  have hθ (a : ℝ) : (travel (travel x 0 a) 1 h).2.2 = x.2.2+h := by simp [travel,direction]
  simp only [cascade,Function.comp_apply,id_eq,steer,one_mul,hθ,ha,hb,hc]
  exact endpoint _ _ hh

theorem small_components {w : Pose} {r : ℝ} (hw : ‖w‖ ≤ r) :
    |w.1| ≤ r ∧ |w.2.1| ≤ r ∧ |w.2.2| ≤ r := by
  simpa [Prod.norm_def,Real.norm_eq_abs] using hw

theorem small_controls {w : Pose} {h L : ℝ} (hh : 0 < sin h)
    (hw : ‖w‖ ≤ L*sin h/4) :
    (∀ θ, |legOne w h θ| ≤ L) ∧ (∀ θ, |legTwo w h θ| ≤ L) := by
  obtain ⟨h₁,h₂,_⟩ := small_components hw
  have hp : 0 ≤ L*sin h/4 := (norm_nonneg _).trans hw
  have bound {a b c d : ℝ} (ha : |a| ≤ L*sin h/4) (hb : |b| ≤ L*sin h/4)
      (hc : |c| ≤ 1) (hd : |d| ≤ 1) : |(a*c-b*d)/sin h| ≤ L := by
    rw [abs_div,abs_of_pos hh,div_le_iff₀ hh]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul]
    have he := mul_le_of_le_one_right (abs_nonneg a) hc
    have hf := mul_le_of_le_one_right (abs_nonneg b) hd
    linarith
  exact ⟨fun _ => bound h₁ h₂ (abs_sin_le_one _) (abs_cos_le_one _),
    fun _ => bound h₂ h₁ (abs_cos_le_one _) (abs_sin_le_one _)⟩

theorem translation_energy (z : Pose) {R L r : ℝ} (hL : 0 < L) (hu : L ≤ 1)
    (hR : r+4*L ≤ R) (w : Pose) (hw : ‖w‖ ≤ L*sin (L/2)/4) (f : smooth) :
    (∫ x in closedBall z r, (f.val (x+w)-f.val x)^2) ≤
      30 * ∫ y in closedBall z R, flat f y := by
  let h := L/2
  have hh : 0 < sin h := sin_pos_of_pos_of_lt_pi (half_pos hL) (by unfold h; linarith [pi_gt_three])
  have hc : ∀ _ : ℝ, |h| ≤ L := fun _ => by rw [abs_of_pos (half_pos hL)]; linarith
  have hd : ∀ _ : ℝ, |w.2.2-h| ≤ L := by
    intro _
    have hs := mul_le_of_le_one_right hL.le (Real.sin_le_one h)
    have hθ : |w.2.2| ≤ L*sin h/4 := (small_components hw).2.2
    refine (abs_sub _ _).trans ?_
    rw [abs_of_pos (show 0 < h from half_pos hL)]
    unfold h at *
    linarith
  obtain ⟨ha,hb⟩ := small_controls hh hw
  have h₁ : Continuous (legOne w h) := by unfold legOne; fun_prop
  have h₂ : Continuous (legTwo w h) := by unfold legTwo; fun_prop
  have ha' := (Run.start z r R).append h₁ (steer_plane h₁) ha hu (by linarith)
  have hb' := ha'.append continuous_const (steer_angle h) hc hu (by linarith)
  have hc' := hb'.append h₂ (steer_plane h₂) hb hu (by linarith)
  have hd' := hc'.append continuous_const (steer_angle (w.2.2-h)) hd hu (by linarith)
  have H := hd'.cost f
  change (∫ x in closedBall z r, (f.val (cascade w h x)-f.val x)^2) ≤ _ at H
  rw [cascade_eq w hh.ne'] at H
  norm_num at H
  exact H

end Trial
end Lift
end Vision
end BridgeSpectrum
