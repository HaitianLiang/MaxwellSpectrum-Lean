import DiffCommute

/-! Metric equivariance of the lifted balls and equality of the actual finite-radius conditioning ratios. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


open Metric

theorem reindex_dist {X : Type*} [PseudoMetricSpace X] (σ : Perm n) (x y : Fin n → X) :
    dist (reindex σ x) (reindex σ y) = dist x y := by
  have h (r : ℝ) (hr : 0 ≤ r) :
      dist (reindex σ x) (reindex σ y) ≤ r ↔ dist x y ≤ r := by
    rw [dist_pi_le_iff hr,dist_pi_le_iff hr]
    symm
    exact σ.surjective.forall
  exact le_antisymm ((h _ dist_nonneg).mpr le_rfl) ((h _ dist_nonneg).mp le_rfl)

theorem cover_dist (σ : Perm n) (x y : Cover n) :
    dist (coverPerm σ x) (coverPerm σ y) = dist x y := by
  change max (dist (reindex σ x.1) (reindex σ y.1)) (dist (reindex σ x.2) (reindex σ y.2)) = _
  rw [reindex_dist,reindex_dist]
  rfl

theorem cover_inverse (σ : Perm n) (x : Cover n) :
    coverPerm σ.symm (coverPerm σ x) = x := by
  simp [coverPerm,reindex,Function.comp_def]

theorem full_inverse (hn : 3 ≤ n) (σ : Perm n) (x : Full n) :
    fullPerm hn σ.symm (fullPerm hn σ x) = x := by
  change fullPerm hn σ.symm (quotientPoint (coverPerm σ (liftState hn x))) = _
  rw [full_project,cover_inverse,liftState_spec]

theorem tube_perm (hn : 3 ≤ n) (σ : Perm n) (b : Cover n) (r : ℝ) :
    fullPerm hn σ ⁻¹' tube (coverPerm σ b) r = tube b r := by
  ext x
  constructor
  · rintro ⟨z,hz,hx⟩
    refine ⟨coverPerm σ.symm z,?_,?_⟩
    · rw [mem_ball,← cover_inverse σ b,cover_dist]
      exact hz
    rw [← full_project hn σ.symm,hx,full_inverse]
  rintro ⟨z,hz,rfl⟩
  exact ⟨coverPerm σ z,by rw [mem_ball,cover_dist]; exact hz,(full_project hn σ z).symm⟩

theorem ratio_perm (hn : 3 ≤ n) (T t : ℝ) (σ : Perm n) (b : Cover n)
    {S : Set (State n)} (hS : MeasurableSet S) (r : ℝ) :
    (experiment (prior hn T) hn t).real ((relabel hn σ ⁻¹' S) ×ˢ tube b r) /
      (terminal (prior hn T) hn t).real (tube b r) =
    (experiment (prior hn T) hn t).real (S ×ˢ tube (coverPerm σ b) r) /
      (terminal (prior hn T) hn t).real (tube (coverPerm σ b) r) := by
  let m := experiment (prior hn T) hn t
  let p := Prod.map (relabel hn σ) (fullPerm hn σ)
  have hp : MeasurePreserving p m m := experiment_invariant hn T t σ
  have hu := tube_meas hn (coverPerm σ b) r
  have h₁ := hp.measure_preimage (hS.prod hu).nullMeasurableSet
  have he : p ⁻¹' (S ×ˢ tube (coverPerm σ b) r) = (relabel hn σ ⁻¹' S) ×ˢ tube b r := by
    rw [← tube_perm hn σ b r]
    rfl
  rw [he] at h₁
  have h₂ := hp.measure_preimage (measurable_snd hu).nullMeasurableSet
  have hf : p ⁻¹' (Prod.snd ⁻¹' tube (coverPerm σ b) r) = Prod.snd ⁻¹' tube b r := by
    rw [← tube_perm hn σ b r]
    rfl
  rw [hf] at h₂
  simp only [measureReal_def,terminal,Measure.map_apply measurable_snd hu,
    Measure.map_apply measurable_snd (tube_meas hn b r)]
  rw [h₁,h₂]

end Roots
end MaxwellNetwork
