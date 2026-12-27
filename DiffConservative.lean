import DiffDominated

/-! An unconditional zero mode. Compact smooth core approximation in the full graph norm. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


variable (hn : 3 ≤ n) {T : ℝ} (ht : 0 < T)

def unitMass : Physical hn T :=
  letI := maxwell_probability hn ht
  Pair.ind (maxwellMeasure hn T) MeasurableSet.univ

theorem unitMass_repr :
    ⇑(unitMass hn ht) =ᵐ[maxwellMeasure hn T] (fun _ => (1:ℝ)) := by
  haveI := maxwell_probability hn ht
  have h : ⇑(unitMass hn ht) =ᵐ[maxwellMeasure hn T]
      Set.univ.indicator (fun _ => (1:ℝ)) := indicatorConstLp_coeFn (hs := MeasurableSet.univ)
        (hμs := measure_ne_top _ _)
  simpa using h

theorem unitMass_norm : ‖unitMass hn ht‖ = 1 := by
  haveI := maxwell_probability hn ht
  have hs : ‖unitMass hn ht‖^2 = 1 := by
    rw [← real_inner_self_eq_norm_sq,unitMass,Pair.ind_pair]
    simp
  nlinarith [norm_nonneg (unitMass hn ht)]

def flatJet : Jet hn T :=
  (WithLp.equiv 2 _).symm fun j => Option.casesOn j (unitMass hn ht) (fun _ => 0)

theorem flat_repr (j : Slot n) : ⇑(flatJet hn ht j) =ᵐ[maxwellMeasure hn T]
    fun x => component hn (cutoff 0) x j := by
  cases j with
  | none =>
    refine (unitMass_repr hn ht).trans (ae_of_all _ fun x => ?_)
    change (1:ℝ) = spatialBump n ((0:ℝ) • x.val.2)
    rw [zero_smul]
    exact ((spatialBump n).eventuallyEq_one.self_of_nhds).symm
  | some u =>
    change ⇑(0 : Physical hn T) =ᵐ[maxwellMeasure hn T] _
    simp only [cutoff_diff,zero_smul,map_zero]
    exact Lp.coeFn_zero _ _ _

theorem flat_graph : flatJet hn ht ∈ jetGraph hn T := by
  haveI := maxwell_probability hn ht
  let a := fun k : ℕ => 1 / ((k : ℝ)+1)
  have ha (k : ℕ) : 0 < a k := by unfold a; positivity
  have ha' (k : ℕ) : |a k| ≤ 1 := by
    rw [abs_of_pos (ha k)]
    exact div_le_self (by norm_num) (by simp)
  obtain ⟨C,hC⟩ := cutoff_bound hn
  let f := fun (k : ℕ) (j : Slot n) (x : State n) => component hn (cutoff (a k)) x j
  have hf (k : ℕ) (j : Slot n) : MemLp (f k j) 2 (maxwellMeasure hn T) :=
    MemLp.of_bound (cutoff_meas hn (a k) j).aestronglyMeasurable C
      (ae_of_all _ fun x => hC _ (ha' k) x j)
  let u := fun k : ℕ => (show Jet hn T from (WithLp.equiv 2 _).symm
    fun j => (hf k j).toLp (f k j))
  have he (k : ℕ) (j : Slot n) : ⇑(u k j) =ᵐ[maxwellMeasure hn T] f k j :=
    (hf k j).coeFn_toLp
  have hu (k : ℕ) : u k ∈ coreSet hn T := ⟨_,cutoff_smooth n (ha k),he k⟩
  have h (j : Slot n) : Tendsto (fun k => u k j) atTop (𝓝 (flatJet hn ht j)) := by
    refine bounded_two _ _ (fun k => f k j) _ (fun k => he k j) (flat_repr hn ht j)
      (fun k => cutoff_meas hn (a k) j) (cutoff_meas hn 0 j) C
      (fun k x => hC _ (ha' k) x j) (fun x => hC 0 (by norm_num) x j) ?_
    exact fun x => ((cutoff_cont hn x j).tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Slot n => Physical hn T)
  have hd : Tendsto (fun k => e (u k)) atTop (𝓝 (e (flatJet hn ht))) := tendsto_pi_nhds.mpr h
  have hlim : Tendsto u atTop (𝓝 (flatJet hn ht)) := by
    exact (e.symm.continuous.tendsto (e (flatJet hn ht))).comp hd
  exact mem_closure_of_tendsto hlim (Eventually.of_forall fun k => Submodule.subset_span (hu k))

theorem flat_domain : flatJet hn ht ∈ formDomain hn T := by
  refine ⟨flat_graph hn ht, (Submodule.mem_orthogonal' _ _).mpr ?_⟩
  intro w hw
  have hz : w none = 0 := hw.2
  rw [PiLp.inner_apply,Fintype.sum_option,hz]
  simp [flatJet]

def constantMode : formDomain hn T := ⟨flatJet hn ht,flat_domain hn ht⟩

theorem constant_value : inclusion hn T (constantMode hn ht) = unitMass hn ht := rfl

theorem constant_energy : energy (inclusion hn T) (constantMode hn ht) = 0 := by
  rw [energy_formula]
  exact sum_eq_zero (fun _ _ => by change ‖(0 : Physical hn T)‖^2 = 0; simp)

end Roots
end MaxwellNetwork
