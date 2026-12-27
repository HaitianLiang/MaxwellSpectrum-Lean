import DiffReduction

/-! Centering at the mean over all wells instead of the mean over the whole space. This step is independent of any recovery bound. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


open scoped RealInnerProductSpace

variable (hn : 3 ≤ n) {T r : ℝ} (ht : 0 < T)

theorem center_bound {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    (v e : D) (hm : ‖e‖ = 1) (a : ℝ) :
    ‖v - (⟪e,v⟫ / ‖e‖^2) • e‖^2 ≤ ‖v - a • e‖^2 := by
  rw [hm,one_pow,div_one,norm_sub_sq_real,norm_sub_sq_real,real_inner_smul_right,
    real_inner_smul_right,real_inner_comm v e,norm_smul,norm_smul,hm]
  simp only [mul_pow,Real.norm_eq_abs,sq_abs]
  nlinarith [sq_nonneg (a - ⟪v,e⟫)]

theorem variance_le_shift (x : formDomain hn T) (a : ℝ) :
    BridgeSpectrum.variance (inclusion hn T) (constantMode hn ht) x ≤
      ‖inclusion hn T (x - a • constantMode hn ht)‖^2 := by
  let e := unitMass hn ht
  let v := inclusion hn T x
  have hm : ‖e‖ = 1 := unitMass_norm hn ht
  simp only [BridgeSpectrum.variance,centered,map_sub,map_smul,constant_value hn ht]
  exact center_bound v e hm a

theorem overlap_pos (hr : 0 < r) : 0 < massCoeff hn ht r := by
  haveI := maxwell_probability hn ht
  let i := originIndex hn
  have hm : 0 < (maxwellMeasure hn T).real (well r i) :=
    ENNReal.toReal_pos (well_mass_pos hn ht hr i).ne' (measure_ne_top _ _)
  have h : massCoeff hn ht r = wellCoordinates hn ht r (unitMass hn ht) i :=
    (mass_overlap hn ht r i).symm.trans (coordinates_apply hn ht r (unitMass hn ht) i).symm
  rw [h,coordinates_mean,norm_raw,integral_congr_ae (ae_restrict_of_ae (unitMass_repr hn ht)),
    setIntegral_const,smul_eq_mul,mul_one]
  exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hm)) hm

theorem center_on_wells (hr : 0 < r) (x : formDomain hn T) :
    ∃ y : formDomain hn T, total n (scoreMap hn ht r y.val) = 0 ∧
      energy (inclusion hn T) y = energy (inclusion hn T) x ∧
      BridgeSpectrum.variance (inclusion hn T) (constantMode hn ht) x ≤ ‖inclusion hn T y‖^2 := by
  let e := constantMode hn ht
  let F := (total n).comp ((scoreMap hn ht r).toLinearMap.comp (formDomain hn T).subtype)
  have hp : 0 < F e := by
    have h (i : Fin n) : scoreMap hn ht r e.val i = massCoeff hn ht r :=
      (coordinates_apply hn ht r (unitMass hn ht) i).trans (mass_overlap hn ht r i)
    change 0 < ∑ i, scoreMap hn ht r e.val i
    simp_rw [h]
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact mul_pos (by exact_mod_cast (show 0 < n by omega)) (overlap_pos hn ht hr)
  let a := F x / F e
  refine ⟨x - a • e,?_,?_,variance_le_shift hn ht x a⟩
  · change F (x - a • e) = 0
    rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hp.ne',sub_self]
  · rw [sub_eq_add_neg,← neg_smul]
    exact add_constant_energy hn ht _ x

end Roots
end MaxwellNetwork
