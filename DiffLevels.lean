import DiffFullSupport

/-! The physical constant is a normalized weak mode. The second min-max problem is nonempty at every positive time. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


open scoped RealInnerProductSpace

variable (hn : 3 ≤ n) {T : ℝ} (ht : 0 < T)

theorem constant_weak : WeakMode (inclusion hn T) 0 (constantMode hn ht) := by
  intro x
  rw [add_zero,one_mul]
  change ⟪flatJet hn ht,x.val⟫ = ⟪unitMass hn ht,x.val none⟫
  rw [PiLp.inner_apply,Fintype.sum_option]
  simp [flatJet]

theorem constant_nonzero : inclusion hn T (constantMode hn ht) ≠ 0 := by
  rw [constant_value,← norm_ne_zero_iff,unitMass_norm]
  norm_num

theorem constant_ortho :
    Ortho (inclusion hn T) (fun _ : Fin 1 => constantMode hn ht) := by
  intro i j
  rw [if_pos (Subsingleton.elim i j),real_inner_self_eq_norm_sq,constant_value,unitMass_norm,one_pow]

theorem first_zero (ht : 0 < T) : lowValue (inclusion hn T) 0 = 0 := by
  have h := diagonal_trial (r := 0) le_rfl (constant_ortho hn ht)
    (fun i j hij => (hij (Subsingleton.elim i j)).elim)
    (fun _ => (constant_energy hn ht).le)
  exact le_antisymm (level_le h) (level_nonneg ⟨_,h⟩)

theorem bump_mode (ht : 0 < T) : ∃ x : formDomain hn T, ∀ᵐ z ∂maxwellMeasure hn T,
    inclusion hn T x z = spatialBump n z.val.2 := by
  haveI := maxwell_probability hn ht
  obtain ⟨C,hC⟩ := cutoff_bound hn
  let f := fun (j : Slot n) (x : State n) => component hn (cutoff 1) x j
  have hf (j : Slot n) : MemLp (f j) 2 (maxwellMeasure hn T) :=
    MemLp.of_bound (cutoff_meas hn 1 j).aestronglyMeasurable C
      (ae_of_all _ fun x => hC 1 (by norm_num) x j)
  let w : Jet hn T := (WithLp.equiv 2 _).symm fun j => (hf j).toLp (f j)
  have hw : w ∈ coreSet hn T := ⟨_,cutoff_smooth n one_pos,fun j => (hf j).coeFn_toLp⟩
  obtain ⟨x,hx,_⟩ := minimal_lift hn T (v := w)
    (Submodule.le_topologicalClosure _ (Submodule.subset_span hw))
  refine ⟨x,?_⟩
  rw [hx,value_apply]
  filter_upwards [(hf none).coeFn_toLp] with z hz
  change w none z = spatialBump n z.val.2
  change w none z = spatialBump n ((1:ℝ) • z.val.2) at hz
  rwa [one_smul] at hz

theorem second_available (ht : 0 < T) :
    (bounds (inclusion hn T).toLinearMap (energy (inclusion hn T)) 2).Nonempty := by
  let L := inclusion hn T
  let e := constantMode hn ht
  obtain ⟨v,hv⟩ := bump_mode hn ht
  have hnz : centered L e v ≠ 0 := by
    intro hz
    let c := ⟪L e,L v⟫ / ‖L e‖^2
    have he : L v = c • unitMass hn ht := by
      have hh : v = c • e := sub_eq_zero.mp hz
      exact (congrArg L hh).trans (map_smul L c e)
    apply bump_nonconstant hn ht c
    change ∀ᵐ z ∂maxwellMeasure hn T, L v z = _ at hv
    rw [he] at hv
    filter_upwards [hv,Lp.coeFn_smul c (unitMass hn ht),unitMass_repr hn ht] with z h₁ h₂ h₃
    rw [← h₁,h₂,Pi.smul_apply,h₃,smul_eq_mul,mul_one]
  have hz (i : Fin 1) : lowValue L i.val = 0 := by
    rw [Subsingleton.elim i 0]
    exact first_zero hn ht
  let F : Modes L 0 1 := ⟨fun _ => e,constant_ortho hn ht,
    fun i => by rw [hz]; exact constant_weak hn ht,fun i => (hz i).le,
    fun x _ i => by rw [hz,zero_mul]; exact energy_positive hn T x⟩
  have h : centered L e v ∈ rest L F.v := fun _ => center_orth (constant_nonzero hn ht) v
  obtain ⟨z,hz',hz₁,_⟩ := shell_normalize (inclusion_inj hn T) h hnz
  have hq := energy_positive hn T z
  exact ⟨_,F.trial_extend hz' hz₁ le_rfl hq (fun i => (hz i).le.trans hq)⟩

end Roots
end MaxwellNetwork
