import DiffUnitary

/-! Disjoint equal-radius angular neighbourhoods around the Maxwell midpoints, with their exact permutation rule. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


open Metric

def halfRay (i : Fin n) := (1/2:ℝ) • ray i
def well (r : ℝ) (i : Fin n) : Set (State n) :=
  (fun x : State n => (x.val.1,(0 : Space n))) ⁻¹' tube (halfRay i,0) r

theorem well_meas (hn : 3 ≤ n) (r : ℝ) (i : Fin n) : MeasurableSet (well r i) :=
  (measurable_subtype_coe.fst.prodMk measurable_const) (tube_meas hn _ _)

theorem half_sum (i : Fin n) : ∑ k, halfRay i k = 0 := by
  simp [halfRay,← mul_sum,ray_sum]

theorem well_iff (r : ℝ) (i : Fin n) (x : State n) :
    x ∈ well r i ↔ ∃ y ∈ ball (halfRay i) r, project y = x.val.1 := by
  constructor
  · rintro ⟨⟨y,q⟩,hy,he⟩
    rw [← ball_prod_same] at hy
    exact ⟨y,hy.1,(Prod.mk.inj he).1⟩
  rintro ⟨y,hy,he⟩
  refine ⟨(y,0),?_,Prod.ext he rfl⟩
  rw [← ball_prod_same]
  exact ⟨hy,mem_ball_self ((dist_nonneg).trans_lt (mem_ball.mp hy))⟩

theorem disjoint_wells {r : ℝ} (hr : r ≤ 1/4) {i j : Fin n} (hij : i ≠ j) :
    Disjoint (well r i) (well r j) := by
  apply Set.disjoint_left.mpr
  intro x hi hj
  obtain ⟨a,ha,he⟩ := (well_iff _ _ _).mp hi
  obtain ⟨b,hb,hf⟩ := (well_iff _ _ _).mp hj
  obtain ⟨z,_,hz⟩ : (lattice n).r a b := Quotient.exact (he.trans hf.symm)
  have h₁ := (dist_le_pi_dist a (halfRay i) i).trans_lt (mem_ball.mp ha)
  have h₂ := (dist_le_pi_dist b (halfRay j) i).trans_lt (mem_ball.mp hb)
  simp only [Real.dist_eq,abs_lt,halfRay,Pi.smul_apply,smul_eq_mul,ray,axis,hij,
    if_true,if_false] at h₁ h₂
  have hl : (0:ℝ) < z i := by linarith [hz i]
  have hu : (z i:ℝ) < 1 := by linarith [hz i]
  have hl' : (0:ℤ) < z i := by exact_mod_cast hl
  have hu' : z i < 1 := by exact_mod_cast hu
  omega

theorem perm_half (σ : Perm n) (i : Fin n) :
    coverPerm σ (halfRay i,0) = (halfRay (σ.symm i),0) := by
  refine Prod.ext ?_ rfl
  exact congrArg ((1/2:ℝ) • ·) (ray_perm σ i)

theorem perm_well (hn : 3 ≤ n) (σ : Perm n) (r : ℝ) (i : Fin n) :
    relabel hn σ ⁻¹' well r i = well r (σ i) := by
  have he := tube_perm hn σ (halfRay (σ i),0) r
  rw [perm_half,σ.symm_apply_apply] at he
  unfold well
  rw [← he]
  rfl

theorem well_mass_eq (hn : 3 ≤ n) {T : ℝ} (ht : 0 < T) (r : ℝ) (i j : Fin n) :
    maxwellMeasure hn T (well r i) = maxwellMeasure hn T (well r j) := by
  have h := (maxwell_invariant hn ht (Equiv.swap j i)).measure_preimage
    (well_meas hn r j).nullMeasurableSet
  rw [perm_well,Equiv.swap_apply_left] at h
  exact h

end Roots
end MaxwellNetwork
