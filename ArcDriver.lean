import ArcRamp

/-! Perturb one independent bridge coordinate before the zero-sum projection. The remaining independent drivers are unchanged. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


theorem arc_driver (i : Fin n) (A : ArcMove source) :
    ∃ B : ArcMove (batch n), B.fee = A.fee ∧
      (∀ s w, ((B.step s w) i).2 = A.step s (w i).2) ∧
      (∀ s w j, j ≠ i → B.step s w j = w j) ∧
      MeasurePreserving (fun w : Drivers n => (w i).2) (batch n) source := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Sample) i
    have he : MeasurePreserving e (batch (n+1)) (probability.prod (batch n)) :=
      measurePreserving_piFinSuccAbove (fun _ => probability) i
    let B : ArcMove probability := (arcStatic stdLaw).prod A
    let F := (B.prod (arcStatic (batch n))).push e.symm e (MeasurePreserving.symm e he) e.measurable
      e.symm.left_inv
    have h (s : ℝ) (w : Drivers (n+1)) : F.step s w = e.symm (B.step s (e w).1,(e w).2) := rfl
    have h₁ : MeasurePreserving (fun w : Drivers (n+1) => w i) (batch (n+1)) probability := by
      have hm : MeasurePreserving Prod.fst (probability.prod (batch n)) probability :=
        ⟨measurable_fst,by rw [Measure.map_fst_prod,measure_univ,one_smul]⟩
      exact hm.comp he
    have h₂ : MeasurePreserving Prod.snd probability source :=
      ⟨measurable_snd,by rw [probability,Measure.map_snd_prod,measure_univ,one_smul]⟩
    refine ⟨F,?_,?_,?_,h₂.comp h₁⟩
    · change 0+A.fee+0 = _
      ring
    · intro s w
      rw [h]
      unfold e
      rw [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv_apply,Fin.insertNth_apply_same]
      rfl
    · intro s w j hj
      obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hj
      rw [h]
      unfold e
      rw [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv_apply,Fin.insertNth_apply_succAbove]
      rfl

theorem arc_projection (i : Fin n) (x y : Coord n) (c : ℝ) (hi : y i = x i+c)
    (ho : ∀ j, j ≠ i → y j = x j) (j : Fin n) :
    center y j = center x j + c * ray i j := by
  have h (k) : y k = x k + (if k = i then c else 0) := by
    by_cases hk : k = i
    · subst k; simpa using hi
    simp [hk,ho _ hk]
  unfold center ray axis
  simp_rw [h,sum_add_distrib]
  simp only [sum_ite_eq',Finset.mem_univ,if_true]
  split <;> ring

theorem arc_fluct (m : ℕ) (b : Bool) (i : Fin n) :
    ∃ A : ArcMove (batch n), A.fee = 2^m-1 ∧
      ∀ s, ∀ᵐ w ∂batch n, ∀ u ∈ unitTime, ∀ j : Fin n,
        fluct (forgetEnd (A.step s w)) u j =
          fluct (forgetEnd w) u j + (s * arcAdjust m b u) * ray i j := by
  obtain ⟨A,ha,hi,ho,hm⟩ := arc_driver i (arcTree m b)
  refine ⟨A,ha.trans (arcTree_fee m b),?_⟩
  intro s
  filter_upwards [hm.quasiMeasurePreserving.ae (arc_bridge m b s)] with w hw
  intro u hu j
  refine arc_projection i _ _ _ ?_ ?_ j
  · simp only [forgetEnd,hi]
    exact hw u hu
  intro k hk
  simp only [forgetEnd,ho s w k hk]

end Roots
end MaxwellNetwork
