import DiffLower

/-! A finite-time upper bound from one smooth function, without any localization or lower inequality. -/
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

theorem well_center_lb (hr : 0 < r) (hs : r ≤ 1/4) (i : Fin n) (a : ℝ) :
    √(1-1/(n:ℝ)) ≤ ‖unitWell hn ht r i - a • unitMass hn ht‖ := by
  let m := trialAvg (unitWell hn ht r)
  let e := unitMass hn ht
  have hp : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hm : ‖m‖^2 = 1 / (n:ℝ) :=
    (eq_div_iff hp).mpr ((mul_comm _ _).trans (avg_well_sq hn ht hr hs))
  have h : ⟪e,m⟫ = massCoeff hn ht r := by
    unfold e m trialAvg
    rw [real_inner_smul_right,inner_sum]
    simp_rw [mass_overlap]
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,inv_mul_cancel_left₀ hp]
  have hi := sq_nonneg ‖m-a • e‖
  rw [norm_sub_sq_real,real_inner_smul_right,real_inner_comm e m,h,hm] at hi
  apply Real.sqrt_le_iff.mpr
  refine ⟨norm_nonneg _,?_⟩
  rw [norm_sub_sq_real,real_inner_smul_right,real_inner_comm (unitMass hn ht) (unitWell hn ht r i),
    mass_overlap,unitWell_norm hn ht hr,one_pow]
  unfold e at hi
  linarith

theorem upper_from_one (ht : 0 < T) (hr : 0 < r) (hs : r ≤ 1/4)
    {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ < √(1-1/(n:ℝ)))
    {f : Full n → ℝ} (hf : testClass f) (i : Fin n)
    (hc : secondMoment hn T f - 2 * scores hn T r f i + 1 ≤ δ^2) :
    physicalGap hn T ≤ physicalEnergy hn T f / (√(1-1/(n:ℝ))-δ)^2 := by
  obtain ⟨v,hv⟩ := core_representative hn ht hf
  have h : ‖valueMap hn T v - unitWell hn ht r i‖ ≤ δ := by
    apply le_of_sq_le_sq _ hd
    rw [norm_sub_sq_real,unitWell_norm hn ht hr,one_pow,moment_eq hn hv,← coordinates_apply]
    change secondMoment hn T f - 2 * scoreMap hn ht r v i + 1 ≤ _
    rwa [scores_eq hn ht r hv]
  have hp : (√(1-1/(n:ℝ))-δ)^2 ≤ physicalVariance hn T f := by
    let a := ⟪unitMass hn ht,valueMap hn T v⟫ / ‖unitMass hn ht‖^2
    rw [← test_variance hn ht hv,centeredCost]
    refine pow_le_pow_left₀ (sub_nonneg.mpr hd'.le) ?_ _
    rw [norm_sub_rev] at h
    have he := (well_center_lb hn ht hr hs i a).trans
      (norm_sub_le_norm_sub_add_norm_sub _ (valueMap hn T v) _)
    exact sub_le_iff_le_add'.mpr (he.trans (add_le_add h le_rfl))
  have hs' := physical_poincare hn ht
  exact (le_div_iff₀ (pow_pos (sub_pos.mpr hd') 2)).mpr
    ((mul_le_mul_of_nonneg_left hp hs'.1).trans (hs'.2.1 f hf))

theorem physical_two_sided (ht : 0 < T) {δ b : ℝ} (h : SmoothBounds hn T r δ b)
    (hd : δ < 1) (hs : δ < √(1-1/(n:ℝ))) :
    0 < physicalGap hn T ∧
    (1-δ^2)*(n*conductanceScale hn T)/(1+δ+b*(n*conductanceScale hn T)) ≤ physicalGap hn T ∧
    physicalGap hn T ≤
      (1+δ)*conductanceScale hn T*((n:ℝ)-1)/(√(1-1/(n:ℝ))-δ)^2 := by
  have hc : 0 < conductanceScale hn T := scale_pos (geometricAlpha_pos hn) ht
  obtain ⟨hp,hl⟩ := positive_from_two hn ht h.radius h.small hd h.loss.le hc h.localize h.lower
  obtain ⟨f,hf,he,hu⟩ := h.upper
  refine ⟨hp.trans_le hl,hl,?_⟩
  exact (upper_from_one hn ht h.radius h.disjoint h.small hs hf (originIndex hn) he).trans
    (div_le_div_of_nonneg_right hu (sq_nonneg _))

end Roots
end MaxwellNetwork
