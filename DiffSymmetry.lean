import DiffTubePerm

/-! The concrete pinned midpoint law is equivariant for every lift and invariant at the common Maxwell endpoint. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


theorem midBridge_perm (hn : 3 ≤ n) {T : ℝ} (ht : 0 < T) (σ : Perm n)
    (b : Cover n) (hb : ∑ i, b.1 i = 0) :
    MeasurePreserving (relabel hn σ) (midBridge hn T b) (midBridge hn T (coverPerm σ b)) := by
  haveI := midpoint_probability hn ht b
  haveI := midpoint_probability hn ht (coverPerm σ b)
  refine ⟨relabel_meas _ _,?_⟩
  ext S hS
  rw [Measure.map_apply (relabel_meas hn σ) hS]
  have hc : ∑ i, (coverPerm σ b).1 i = 0 := (Equiv.sum_comp σ b.1).trans hb
  have h₁ := pinning (prior hn T) hn (half_pos ht) b hb ((relabel_meas hn σ) hS)
  have h₂ := pinning (prior hn T) hn (half_pos ht) (coverPerm σ b) hc hS
  simp_rw [ratio_perm hn T (T/2) σ b hS] at h₁
  have h : (midBridge hn T b).real (relabel hn σ ⁻¹' S) =
      (midBridge hn T (coverPerm σ b)).real S := tendsto_nhds_unique h₁ h₂
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h

theorem ray_perm (σ : Perm n) (i : Fin n) : reindex σ (ray i) = ray (σ.symm i) := by
  funext j
  simp only [reindex,Function.comp_apply,ray,axis,Equiv.eq_symm_apply]

def maxwellMeasure (hn : 3 ≤ n) (T : ℝ) := midBridge hn T (ray (originIndex hn),0)

theorem maxwell_same (hn : 3 ≤ n) (T : ℝ) (i : Fin n) :
    midBridge hn T (ray i,0) = maxwellMeasure hn T := by
  have he : quotientPoint (ray i,0) = quotientPoint (ray (originIndex hn),0) :=
    Prod.ext (same_endpoint _ _) rfl
  unfold maxwellMeasure midBridge
  rw [he]

theorem maxwell_invariant (hn : 3 ≤ n) {T : ℝ} (ht : 0 < T) (σ : Perm n) :
    MeasurePreserving (relabel hn σ) (maxwellMeasure hn T) (maxwellMeasure hn T) := by
  let i := originIndex hn
  have h := midBridge_perm hn ht σ (ray i,0) (ray_sum _)
  have he : coverPerm σ (ray i,0) = (ray (σ.symm i),0) := Prod.ext (ray_perm _ _) rfl
  rw [he,maxwell_same,maxwell_same] at h
  exact h

end Roots
end MaxwellNetwork
