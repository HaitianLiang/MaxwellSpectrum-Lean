import DiffLevels

/-! Optimality at every positive time, including when the optimal rate is zero. The smooth graph and the relaxed energy have exactly the same Poincaré rates. -/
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

theorem domain_optimal :
    IsGreatest (rates (inclusion hn T) (constantMode hn ht)) (lowValue (inclusion hn T) 1) := by
  refine ⟨poincare (inclusion_inj hn T) (energy_positive hn T) (constant_weak hn ht)
    (constant_nonzero hn ht) (first_zero hn ht),?_⟩
  intro s hs
  apply le_csInf (second_available hn ht)
  intro r hr
  obtain ⟨x,hx,hz,hu⟩ := trial_meets_rest (fun _ : Fin 1 => constantMode hn ht)
    (by omega : 1 < 2) hr
  have h := hs x
  rw [BridgeSpectrum.variance,centered,hx 0,zero_div,zero_smul,sub_zero] at h
  have hp := norm_pos_iff.mpr ((map_ne_zero_iff _ (inclusion_inj hn T)).mpr hz)
  exact le_of_mul_le_mul_right (h.trans hu) (pow_pos hp 2)

def centeredCost (v : Jet hn T) :=
  ‖valueMap hn T v - (⟪unitMass hn ht,valueMap hn T v⟫ / ‖unitMass hn ht‖^2) • unitMass hn ht‖^2

theorem cost_variance (x : formDomain hn T) :
    centeredCost hn ht x.val = BridgeSpectrum.variance (inclusion hn T) (constantMode hn ht) x := by
  rw [BridgeSpectrum.variance,centered,map_sub,map_smul,constant_value]
  rfl

theorem cost_integral (v : Jet hn T) :
    centeredCost hn ht v = Pair.integratedVariance (valueMap hn T v) := by
  haveI := maxwell_probability hn ht
  rw [centeredCost,← real_inner_self_eq_norm_sq (unitMass hn ht),unitMass,Pair.ind_pair,inter_self,
    Pair.ind_inner,setIntegral_univ,Pair.l2_square,Pair.integratedVariance]
  set a := (∫ x, valueMap hn T v x ∂maxwellMeasure hn T) / (maxwellMeasure hn T).real Set.univ
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (valueMap hn T v) (a • unitMass hn ht),
    Lp.coeFn_smul a (unitMass hn ht),unitMass_repr hn ht] with x hx hx' h
  change ((valueMap hn T v - a • unitMass hn ht) x)^2 = (valueMap hn T v x - a)^2
  rw [hx,Pi.sub_apply,hx',Pi.smul_apply,h,smul_eq_mul,mul_one]

theorem jet_split (v : Jet hn T) :
    jetCost hn v = ‖v‖^2 - ‖valueMap hn T v‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_option,value_apply,add_sub_cancel_left]
  rfl

theorem relaxed_core {v : Jet hn T} (hv : v ∈ coreSet hn T) :
    ∃ x : formDomain hn T, inclusion hn T x = valueMap hn T v ∧
      energy (inclusion hn T) x ≤ jetCost hn v := by
  have hg : v ∈ jetGraph hn T := Submodule.le_topologicalClosure _ (Submodule.subset_span hv)
  obtain ⟨x,hx,hm⟩ := minimal_lift hn T hg
  refine ⟨x,hx,?_⟩
  rw [jet_split,energy,hx]
  exact sub_le_sub (pow_le_pow_left₀ (norm_nonneg _) (hm v hg rfl) _) le_rfl
  
theorem core_iff {s : ℝ} :
    (∀ v ∈ coreSet hn T, s * centeredCost hn ht v ≤ jetCost hn v) ↔
      s ∈ rates (inclusion hn T) (constantMode hn ht) := by
  constructor
  · intro h x
    rw [← cost_variance,energy_formula]
    refine extend_test hn (a := fun v => s * centeredCost hn ht v)
      (b := jetCost hn) ?_ (cost_continuous hn T) h x
    unfold centeredCost
    fun_prop
  · intro h v hv
    obtain ⟨x,hx,hq⟩ := relaxed_core hn hv
    have he : centeredCost hn ht v = centeredCost hn ht x.val := by
      unfold centeredCost
      rw [← hx]
      rfl
    rw [he,cost_variance]
    exact (h x).trans hq

end Roots
end MaxwellNetwork
