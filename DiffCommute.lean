import DiffPerm

/-! The joint experiment commutes with simultaneous permutations, sample by sample, including the chosen versions of the Itô maps. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


theorem noise_perm (σ : Perm n) (w : Drivers n) (s : ℝ) (i : Fin n) :
    noise (reindex σ w) s i = noise w s (σ i) :=
  center_perm (fun j => standard.W (w j) s) σ i

theorem track_perm (hn : 3 ≤ n) (σ : Perm n) (w : Drivers n) (i : Fin n) :
    track (angularDriver hn i) (reindex σ w) = track (angularDriver hn (σ i)) w := by
  apply ContinuousMap.ext
  intro u
  apply mul_left_cancel₀ (deviation_pos hn).ne'
  change deviation n * (angularDriver hn i).W (reindex σ w) u =
    deviation n * (angularDriver hn (σ i)).W w u
  rw [angular_scale,angular_scale,noise_perm]

theorem advance_perm (hn : 3 ≤ n) (t : ℝ) (σ : Perm n) (x : Cover n) (z : Seeds n) :
    advance hn t (coverPerm σ x) (seedPerm σ z) = fullPerm hn σ (advance hn t x z) := by
  let u : Cover n := (x.1 + jump t z.1,x.2 + cloud hn t x.1 z)
  change _ = fullPerm hn σ (quotientPoint u)
  rw [full_project]
  refine Prod.ext (congrArg project (funext fun i => ?_)) (funext fun i => ?_)
  · change x.1 (σ i) + √t * noise (reindex σ z.1) 1 i = x.1 (σ i) + √t * noise z.1 1 (σ i)
    rw [noise_perm]
  change x.2 (σ i) + displacement hn t (x.1 (σ i)) (reindex σ z.1) i (z.2 (σ i)) =
    x.2 (σ i) + displacement hn t (x.1 (σ i)) z.1 (σ i) (z.2 (σ i))
  unfold displacement
  rw [track_perm]

theorem move_perm (hn : 3 ≤ n) (t : ℝ) (σ : Perm n) (x : State n) (z : Seeds n) :
    move hn t (relabel hn σ x) (seedPerm σ z) = relabel hn σ (move hn t x z) := by
  apply Subtype.ext
  change update hn t (quotientPoint (coverPerm σ (liftState hn x.val))) (seedPerm σ z) = _
  rw [update_project,advance_perm]
  rfl

theorem invariant_image {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {m : Measure X} {p : X → X} {q : Y → Y} {f : X → Y}
    (hp : MeasurePreserving p m m) (hq : Measurable q) (hf : Measurable f)
    (he : ∀ x, f (p x) = q (f x)) :
    MeasurePreserving q (m.map f) (m.map f) := by
  refine ⟨hq,?_⟩
  rw [Measure.map_map hq hf,← show f ∘ p = q ∘ f from funext he,
    ← Measure.map_map hf hp.measurable,hp.map_eq]

theorem prior_invariant (hn : 3 ≤ n) (T : ℝ) (σ : Perm n) :
    MeasurePreserving (relabel hn σ) (prior hn T) (prior hn T) := by
  have he : relabel hn σ (startPoint n) = startPoint n :=
    Subtype.ext (full_project hn σ (0,0))
  refine invariant_image (seed_preserves σ) (relabel_meas hn σ)
    (move_meas hn (T/2) (startPoint n)) fun z => ?_
  exact (congrArg (fun x => move hn (T/2) x (seedPerm σ z)) he.symm).trans
    (move_perm hn (T/2) σ _ _)

theorem experiment_invariant (hn : 3 ≤ n) (T t : ℝ) (σ : Perm n) :
    MeasurePreserving (Prod.map (relabel hn σ) (fullPerm hn σ))
      (experiment (prior hn T) hn t) (experiment (prior hn T) hn t) := by
  refine invariant_image ((prior_invariant hn T σ).prod (seed_preserves σ))
    ((relabel_meas hn σ).prodMap (full_meas hn σ)) (pairSample_meas hn t) fun z => ?_
  exact Prod.ext rfl (congrArg Subtype.val (move_perm hn t σ z.1 z.2))

end Roots
end MaxwellNetwork
