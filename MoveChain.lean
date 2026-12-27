import MoveEnergy

/-! Composition of local volume-preserving flows and their integrated energy bounds. -/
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

theorem steer_dist (i : Fin 2) (g : ℝ → ℝ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (x : Pose) :
    dist (steer i g t x) x ≤ |g x.2.2| := by
  have h : ‖direction i x‖ ≤ 1 := by
    fin_cases i <;> simp [direction,Prod.norm_def,Real.norm_eq_abs,abs_cos_le_one,abs_sin_le_one]
  rw [dist_eq_norm,steer,travel,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_right (mul_nonneg ht.1 (abs_nonneg _)) h).trans
    (mul_le_of_le_one_left (abs_nonneg _) ht.2)

structure Run (z : Pose) (r R a C : ℝ) (P : Pose → Pose) : Prop where
  cont : Continuous P
  preserve : MeasurePreserving P volume volume
  reach : MapsTo P (closedBall z r) (closedBall z a)
  cost : ∀ f : smooth, (∫ x in closedBall z r, (f.val (P x)-f.val x)^2) ≤
    C * ∫ y in closedBall z R, flat f y

variable {z : Pose} {r R a C L : ℝ} {P : Pose → Pose}

theorem Run.start (z : Pose) (r R : ℝ) : Run z r R r 0 id :=
  ⟨continuous_id,MeasurePreserving.id _,fun _ hx => hx,by intro f; simp⟩

theorem Run.append (h : Run z r R a C P) {i : Fin 2} {g : ℝ → ℝ}
    (hg : Continuous g) (hs : ∀ t, MeasurePreserving (steer i g t) volume volume)
    (hb : ∀ θ, |g θ| ≤ L) (hl : L ≤ 1) (hr : a+L ≤ R) :
    Run z r R (a+L) (2+2*C) (steer i g 1 ∘ P) := by
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      MapsTo (steer i g t ∘ P) (closedBall z r) (closedBall z (a+L)) := by
    intro x hx
    have hh := mem_closedBall.mp (h.reach hx)
    exact mem_closedBall.mpr ((dist_triangle _ (P x) _).trans
      ((add_le_add ((steer_dist i g ht (P x)).trans (hb _)) hh).trans (add_comm L a).le))
  have hh := (steer_fixed i hg 1).comp h.cont
  refine ⟨hh,(hs _).comp h.preserve,hd _ ⟨zero_le_one,le_rfl⟩,?_⟩
  intro f
  let B := closedBall z r
  have hB : IsCompact B := isCompact_closedBall _ _
  have h₁ := step_cost hB (isCompact_closedBall z R) f h.preserve h.cont i hg
    (fun θ => (hb θ).trans hl) hs (fun t ht x hx => closedBall_subset_closedBall hr (hd t ht hx))
  have h₂ := h.cost f
  let u := fun x => f.val (steer i g 1 (P x))
  let v := fun x => f.val (P x)
  have hf := (test_C1 f).continuous
  have hu : Continuous u := hf.comp hh
  have hv : Continuous v := hf.comp h.cont
  have hi := ((hu.sub hv).pow 2).continuousOn.integrableOn_compact (μ := volume) hB
  have hj := ((hv.sub hf).pow 2).continuousOn.integrableOn_compact (μ := volume) hB
  have hm : (∫ x in B, (u x-f.val x)^2) ≤
      ∫ x in B, (2:ℝ)*(u x-v x)^2+2*(v x-f.val x)^2 := by
    apply setIntegral_mono_on (((hu.sub hf).pow 2).continuousOn.integrableOn_compact hB)
      ((hi.const_mul _).add (hj.const_mul _)) hB.measurableSet
    intro x _
    simp only [Pi.add_apply]
    linarith only [sq_nonneg (u x-2*v x+f.val x)]
  rw [integral_add (hi.const_mul _) (hj.const_mul _),integral_const_mul,integral_const_mul] at hm
  exact hm.trans ((add_le_add (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 2))).trans (by ring_nf; exact le_rfl))

end Trial
end Lift
end Vision
end BridgeSpectrum
