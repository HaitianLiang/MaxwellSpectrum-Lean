import DiffPrefactor

/-! Independence of the constants from the selected ordered pair of labels. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


open Pair.Rotating

theorem reindex_ray (σ : Perm n) (i : Fin n) : reindex σ (ray (σ i)) = ray i := by
  rw [ray_perm,σ.symm_apply_apply]

theorem reindex_gate (σ : Perm n) (i j : Fin n) :
    reindex σ (gate (σ i) (σ j)) = gate i j := by
  have he : reindex σ (gate (σ i) (σ j)) =
      (1/4:ℝ) • (reindex σ (ray (σ i)) + reindex σ (ray (σ j))) := rfl
  rw [he,reindex_ray,reindex_ray]
  rfl

theorem W_perm (σ : Perm n) (i : Fin n) : weightW (σ i) = weightW i := by
  rw [weightW,← Equiv.prod_comp σ (fun k => amplitude (block 0 (ray (σ i) k)))]
  exact congrArg (fun d : Coord n => ∏ k, amplitude (block 0 (d k))) (reindex_ray σ i)

theorem reindex_leg (σ : Perm n) (a d : Coord n) (x : Space n) :
    legGaussian (reindex σ a) (reindex σ d) (reindex σ x) = legGaussian a d x :=
  Equiv.prod_comp σ (fun i => Sew.spatial 1 (block (a i) (d i)) (x i).1 (x i).2)

theorem side_perm (σ : Perm n) (i j : Fin n) (x : Space n) :
    gateSide i j (reindex σ x) = gateSide (σ i) (σ j) x := by
  have h : reindex σ (gate (σ i) (σ j) - ray (σ i)) = gate i j - ray i :=
    congrArg₂ (· - ·) (reindex_gate σ i j) (reindex_ray σ i)
  unfold gateSide legPair
  rw [← reindex_leg σ 0 (gate (σ i) (σ j)) x,
    ← reindex_leg σ (ray (σ i)) (gate (σ i) (σ j) - ray (σ i)) x,
    h,reindex_ray,reindex_gate]
  rfl

theorem K_perm (σ : Perm n) (i j : Fin n) : weightK (σ i) (σ j) = weightK i j := by
  have hp : MeasurePreserving (reindex σ) (volume : Measure (Space n)) volume :=
    reindex_preserves volume σ
  have he := hp.lintegral_comp (halfProduct_meas (gateSide_meas i j) (gateSide_meas j i))
  simp only [side_perm] at he
  exact congrArg (fun a : ℝ≥0∞ => (2*√2/π)*a.toReal) he

theorem independent_pair {i j p q : Fin n} (hij : i ≠ j) (hpq : p ≠ q) :
    weightW i = weightW p ∧ weightK i j = weightK p q ∧ prefactorN i j = prefactorN p q := by
  obtain ⟨σ,rfl,rfl⟩ := pair_permutation hij hpq
  exact ⟨W_perm σ p,K_perm σ p q,by rw [prefactorN,prefactorN,W_perm,K_perm]⟩

end Roots
end MaxwellNetwork
