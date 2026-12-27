import DiffAverage

/-! The cost of replacing the orbit mean by its projection on constants is exactly the defect of the constant divided by the number of wells. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


open scoped RealInnerProductSpace

variable {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]

theorem residual_dual (v e : D) {a m : ℝ}
    (he : ‖e‖ = 1) (h : ⟪e,v⟫ = a) (hv : m * ‖v‖^2 = 1) :
    ‖e - (m*a) • v‖^2 = m * ‖v - a • e‖^2 := by
  rw [norm_sub_sq_real,norm_sub_sq_real,real_inner_smul_right,real_inner_smul_right,
    real_inner_comm e v,h,norm_smul,norm_smul,he]
  simp only [mul_pow,Real.norm_eq_abs,sq_abs]
  linear_combination (m*a^2-1)*hv

variable (hn : 3 ≤ n) {T r : ℝ} (ht : 0 < T)

def massCoeff (r : ℝ) := ⟪unitMass hn ht,unitWell hn ht r (originIndex hn)⟫

theorem mass_overlap (r : ℝ) (i : Fin n) :
    ⟪unitMass hn ht,unitWell hn ht r i⟫ = massCoeff hn ht r := by
  have h := physical_inner hn ht (Equiv.swap i (originIndex hn))
    (unitMass hn ht) (unitWell hn ht r i)
  rw [unitMass_perm,unitWell_perm,Equiv.swap_apply_left] at h
  exact h.symm

theorem avg_well_sq (hr : 0 < r) (hs : r ≤ 1/4) :
    (n:ℝ) * ‖trialAvg (unitWell hn ht r)‖^2 = 1 := by
  have hp : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  let v := unitWell hn ht r
  have h : ‖∑ i, v i‖^2 = n := by
    have hh : Orthonormal ℝ v := wells_orthonormal hn ht hr hs
    rw [← real_inner_self_eq_norm_sq,sum_inner]
    have he (i : Fin n) : ⟪v i,∑ j, v j⟫ = 1 := by
      rw [inner_sum,sum_eq_single i]
      · rw [real_inner_self_eq_norm_sq,hh.1 i,one_pow]
      · exact fun j _ hj => hh.2 (Ne.symm hj)
      simp
    simp [he]
  change (n:ℝ) * ‖trialAvg v‖^2 = 1
  rw [trialAvg,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,h]
  field_simp
  ring

theorem avg_well_error (hr : 0 < r) (hs : r ≤ 1/4) {δ : ℝ}
    (he : ‖unitMass hn ht - wellEmbedding hn ht hr hs
      (scoreMap hn ht r (flatJet hn ht))‖ ≤ δ) :
    ‖trialAvg (unitWell hn ht r) - massCoeff hn ht r • unitMass hn ht‖ ≤ δ := by
  let m := trialAvg (unitWell hn ht r)
  let a := massCoeff hn ht r
  let e := unitMass hn ht
  have hp : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hi : ⟪e,m⟫ = a := by
    unfold m trialAvg
    rw [real_inner_smul_right,inner_sum]
    unfold e
    simp_rw [mass_overlap]
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,inv_mul_cancel_left₀ hp]
  have hv : wellEmbedding hn ht hr hs (scoreMap hn ht r (flatJet hn ht)) = ((n:ℝ)*a) • m := by
    have h (i : Fin n) : scoreMap hn ht r (flatJet hn ht) i = a :=
      (coordinates_apply hn ht r e i).trans (mass_overlap hn ht r i)
    change (∑ i, scoreMap hn ht r (flatJet hn ht) i • unitWell hn ht r i) = _
    simp_rw [h]
    rw [← Finset.smul_sum]
    unfold m trialAvg
    rw [smul_smul,show (n:ℝ)*a*(n:ℝ)⁻¹ = a by field_simp]
  rw [hv] at he
  refine le_trans ?_ he
  have h := residual_dual m e (unitMass_norm hn ht) hi (avg_well_sq hn ht hr hs)
  have hk : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  exact le_of_sq_le_sq (h.symm ▸ le_mul_of_one_le_left (sq_nonneg _) hk) (norm_nonneg _)

end Roots
end MaxwellNetwork
