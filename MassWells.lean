import MassDecay

/-! Every winding pays either a full unit of extra action or twice the squared distance to a labeled well. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


open Metric

theorem lift_alternative (i : Fin n) (k : Shift n) :
    (∃ j, ray i + shift k = ray j) ∨ 3-1/(n:ℝ) ≤ lengthSq (ray i + shift k) := by
  let z := label i+k.val
  have hz : ∑ j, z j = 1 := by
    simp only [z,Pi.add_apply,sum_add_distrib,label_sum,show ∑ j, k.val j = 0 from k.property,add_zero]
  have he : ray i + shift k = increment z := by
    rw [← increment_label]
    ext j
    simp only [increment,Pi.add_apply,shift,embed,z,Int.cast_add]
    ring
  rw [he]
  rcases lift_bound hz with ⟨j,hj⟩|h
  · exact Or.inl ⟨j,by rw [hj,increment_label]⟩
  exact Or.inr h

theorem cost_outside (i : Fin n) {S : Set (Torus n)} {R : ℝ} (hr : 2*R ≤ 1)
    (hs : ∀ y, project y ∈ S → ∀ j, R ≤ lengthSq (y - halfRay j)) :
    highCost (ray i) S (actionMin n + 2*R) := by
  intro y hy k
  have h : leg y (ray i) k = (ray i + shift k)-y := by unfold leg; abel
  rw [h,len_mid]
  rcases lift_alternative i k with ⟨j,hj⟩|hk
  · rw [hj,ray_length]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hs y hy j) (by norm_num))
  have hp : 0 ≤ lengthSq (y - halfway (ray i + shift k)) :=
    sum_nonneg fun _ _ => sq_nonneg _
  unfold actionMin
  linarith

def outsideWells (n : ℕ) (r : ℝ) : Set (Torus n) :=
  (⋃ j : Fin n, (fun a => (a,(0:Space n))) ⁻¹' tube (halfRay j,0) r)ᶜ

theorem outside_meas (hn : 3 ≤ n) (r : ℝ) : MeasurableSet (outsideWells n r) :=
  (MeasurableSet.iUnion fun i => (measurable_id.prodMk measurable_const) (tube_meas hn (halfRay i,0) r)).compl

theorem outside_state (n : ℕ) (r : ℝ) :
    angularEvent (outsideWells n r) = (⋃ i, well r (n := n) i)ᶜ := by
  ext x
  simp only [angularEvent,outsideWells,well,Set.mem_preimage,Set.mem_compl_iff,Set.mem_iUnion]

theorem small_length_ball {a y : Coord n} {r : ℝ} (hr : 0 < r)
    (h : lengthSq (y-a) < r^2) : y ∈ ball a r := by
  rw [mem_ball,dist_eq_norm,pi_norm_lt_iff hr]
  intro i
  have hu := lt_of_le_of_lt (single_le_sum (f := fun j => ((y-a) j)^2)
    (fun _ _ => sq_nonneg _) (mem_univ i)) h
  rw [Real.norm_eq_abs]
  by_contra! hh
  have hh' := pow_le_pow_left₀ hr.le hh 2
  rw [sq_abs] at hh'
  exact (not_lt.mpr hh') hu

theorem outside_cost (i : Fin n) {r : ℝ} (hr : 0 < r) (hs : r ≤ 1/4) :
    highCost (ray i) (outsideWells n r) (actionMin n + 2*r^2) := by
  apply cost_outside i (by nlinarith)
  intro y hy j
  by_contra! h
  have he : (y,(0:Space n)) ∈ ball (halfRay j,0) r := by
    rw [← ball_prod_same]
    exact ⟨small_length_ball hr h,mem_ball_self hr⟩
  exact hy (Set.mem_iUnion.mpr ⟨j,⟨(y,0),he,rfl⟩⟩)

theorem outside_decay (hn : 3 ≤ n) {r u : ℝ} (hr : 0 < r) (hs : r ≤ 1/4) (hu : u < 2*r^2) :
    Tendsto (fun T => exp (u/T) * (maxwellMeasure hn T).real (⋃ i, well r i)ᶜ)
      (𝓝[>] 0) (𝓝 0) := by
  have h := min_nonnegative (originIndex hn)
  rw [← outside_state]
  exact angular_decay hn _ (outside_meas hn r) (outside_cost (originIndex hn) hr hs)
    (by linarith) (by positivity)

theorem well_mass_identity (hn : 3 ≤ n) {T r : ℝ} (ht : 0 < T) (hs : r ≤ 1/4)
    (i : Fin n) :
    n * (maxwellMeasure hn T).real (well r i) +
      (maxwellMeasure hn T).real (⋃ j, well r j)ᶜ = 1 := by
  haveI := maxwell_probability hn ht
  have hw (j : Fin n) : (maxwellMeasure hn T).real (well r j) =
      (maxwellMeasure hn T).real (well r i) := congrArg ENNReal.toReal (well_mass_eq hn ht r j i)
  have h := measureReal_add_measureReal_compl (μ := maxwellMeasure hn T)
    (MeasurableSet.iUnion (well_meas hn r))
  rw [measureReal_iUnion_fintype (fun _ _ h => disjoint_wells hs h) (well_meas hn r)] at h
  simp_rw [hw] at h
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,measureReal_def,measure_univ,
    ENNReal.toReal_one] using h

theorem well_limit (hn : 3 ≤ n) {r : ℝ} (hr : 0 < r) (hs : r ≤ 1/4) (i : Fin n) :
    Tendsto (fun T => (maxwellMeasure hn T).real (well r i)) (𝓝[>] 0) (𝓝 (1/(n:ℝ))) := by
  have h := outside_decay hn hr hs (show 0 < 2*r^2 by positivity)
  simp only [zero_div,Real.exp_zero,one_mul] at h
  have hl := (h.const_sub 1).div_const (n:ℝ)
  rw [sub_zero] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with T ht
  have hv := well_mass_identity hn (show 0 < T from ht) hs i
  have hp : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  exact (div_eq_iff hp).mpr (by linarith)

end Roots
end MaxwellNetwork
