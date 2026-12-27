import Modes
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! The orthogonal projection onto the entire low space and quantitative leakage. -/
noncomputable section
open scoped RealInnerProductSpace
namespace BridgeSpectrum
variable {D H K : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  {L : D →L[ℝ] H} {n : ℕ} {s δ b : ℝ} {g : K → ℝ}

namespace Modes
variable (F : Modes L s n)

theorem energy_sum (a : Coeff n) :
    energy L (combine F.v a) = ∑ i, lowValue L i.val * (a i)^2 := by
  have h : ‖combine F.v a‖^2 =
      ∑ i, (1 + lowValue L i.val) * (a i)^2 := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => lhs; change ∑ i, a i • F.v i
    rw [sum_inner]
    exact Finset.sum_congr rfl fun i _ => by
      rw [real_inner_smul_left,F.eigen i,combine_coeff F.orth]; ring
  unfold energy
  rw [h,combine_mass F.orth,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem cap_sum (a : Coeff n) :
    energy L (combine F.v a) ≤ s*‖L (combine F.v a)‖^2 := by
  rw [F.energy_sum,combine_mass F.orth,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (F.cap i) (sq_nonneg _)

def coeff (z : H) : Coeff n := fun i => ⟪L (F.v i),z⟫

def proj : H →L[ℝ] H :=
  ∑ i, (innerSL ℝ (L (F.v i))).smulRight (L (F.v i))

theorem proj_eq (z : H) : F.proj z = L (combine F.v (F.coeff z)) := by
  change _ = L (∑ i, ⟪L (F.v i),z⟫ • F.v i)
  simp [proj,ContinuousLinearMap.sum_apply,innerSL_apply]

theorem residual (z : H) (a : Coeff n) :
    ⟪z-F.proj z,L (combine F.v a)⟫ = 0 := by
  have he (i : Fin n) : ⟪L (F.v i),z-F.proj z⟫ = 0 := by
    rw [F.proj_eq,inner_sub_right,combine_coeff F.orth]
    exact sub_self _
  change ⟪z-F.proj z,L (∑ i, a i • F.v i)⟫ = 0
  rw [real_inner_comm,map_sum,sum_inner]
  simp [real_inner_smul_left,he]

theorem fixes (a : Coeff n) : F.proj (L (combine F.v a)) = L (combine F.v a) := by
  rw [F.proj_eq]
  congr 2
  exact funext (combine_coeff F.orth a)

theorem proj_contract (z : H) : ‖F.proj z‖ ≤ ‖z‖ ∧ ‖z-F.proj z‖ ≤ ‖z‖ := by
  have h := F.residual z (F.coeff z)
  rw [← F.proj_eq,inner_sub_left,real_inner_self_eq_norm_sq] at h
  have hq := norm_sub_sq_real z (F.proj z)
  constructor
  · exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by nlinarith [sq_nonneg ‖z-F.proj z‖])
  · exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by nlinarith [sq_nonneg ‖F.proj z‖])

theorem near (C : Comparison L.toLinearMap (energy L) g δ b)
    (hs : 0 ≤ s) (a : Coeff n) :
    ‖L (combine F.v a) - C.J (C.P (combine F.v a))‖ ≤
      (δ + Real.sqrt (b*s))*‖L (combine F.v a)‖ := by
  refine (C.approx _).trans ?_
  rw [add_mul]
  apply add_le_add le_rfl
  have h := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (F.cap_sum a) C.b0.le)
  rw [← mul_assoc,Real.sqrt_mul (mul_nonneg C.b0.le hs),Real.sqrt_sq (norm_nonneg _)] at h
  exact h

theorem onto [FiniteDimensional ℝ K]
    (C : Comparison L.toLinearMap (energy L) g δ b)
    (hs : 0 ≤ s) (hdim : Module.finrank ℝ K = n)
    (ht : δ + Real.sqrt (b*s) ≤ 1/2) :
    Function.Surjective (C.P.comp (combine F.v)) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (show Module.finrank ℝ (Coeff n) = Module.finrank ℝ K by simp [Coeff,hdim])).mp
  apply C.trial_injective _ F.cap_sum (Real.sqrt_nonneg (b*s))
    (Real.sq_sqrt (mul_nonneg C.b0.le hs)).symm.le (by linarith)
  intro a c h
  exact funext fun i => by rw [← combine_coeff F.orth a i,← combine_coeff F.orth c i,h]

end Modes

variable [CompleteSpace H] [FiniteDimensional ℝ K]

def sector (J : K →ₗᵢ[ℝ] H) : H →L[ℝ] H :=
  J.toContinuousLinearMap.comp (ContinuousLinearMap.adjoint J.toContinuousLinearMap)

theorem sector_orth (J : K →ₗᵢ[ℝ] H) (z : H) (u : K) :
    ⟪z-sector J z,J u⟫ = 0 := by
  change ⟪z-J ((ContinuousLinearMap.adjoint J.toContinuousLinearMap) z),J u⟫ = 0
  rw [inner_sub_left,J.inner_map_map,ContinuousLinearMap.adjoint_inner_left]
  exact sub_self _

theorem sector_best (J : K →ₗᵢ[ℝ] H) (z : H) (u : K) :
    ‖z-sector J z‖ ≤ ‖z-J u‖ := by
  let v := ContinuousLinearMap.adjoint J.toContinuousLinearMap z
  have hh := sector_orth J z (v-u)
  rw [map_sub] at hh
  have he : J v = sector J z := rfl
  rw [he] at hh
  have h := norm_add_sq_real (z-sector J z) (sector J z-J u)
  rw [hh, sub_add_sub_cancel] at h
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by nlinarith [sq_nonneg ‖sector J z-J u‖])

namespace Modes
variable (F : Modes L s n)

theorem backward (C : Comparison L.toLinearMap (energy L) g δ b)
    (hs : 0 ≤ s) (hdim : Module.finrank ℝ K = n)
    (ht : δ + Real.sqrt (b*s) ≤ 1/2) (z : H) :
    ‖sector C.J (z-F.proj z)‖ ≤ 2*(δ + Real.sqrt (b*s))*‖z‖ := by
  let w := z-F.proj z
  let u := ContinuousLinearMap.adjoint C.J.toContinuousLinearMap w
  let e := δ + Real.sqrt (b*s)
  have he : 0 ≤ e := add_nonneg C.d0 (Real.sqrt_nonneg _)
  have ht' : e ≤ 1/2 := ht
  obtain ⟨a,ha⟩ := F.onto C hs hdim ht u
  change C.P (combine F.v a) = u at ha
  let y := L (combine F.v a)
  have hn : ‖y-C.J u‖ ≤ e*‖y‖ := by rw [← ha]; exact F.near C hs a
  have hy : ‖y‖ ≤ 2*‖C.J u‖ := by
    have h4 : ‖y‖ - ‖C.J u‖ ≤ 1/2*‖y‖ := (norm_sub_norm_le y (C.J u)).trans
      (hn.trans (mul_le_mul_of_nonneg_right ht' (norm_nonneg y)))
    linarith only [h4]
  have h1 : ⟪w,C.J u⟫ = ‖C.J u‖^2 := by
    have h := sector_orth C.J w u
    change ⟪w-C.J u,C.J u⟫ = 0 at h
    rw [inner_sub_left,real_inner_self_eq_norm_sq] at h
    exact sub_eq_zero.mp h
  have h2 : ⟪w,y⟫ = 0 := F.residual z a
  have h3 : ‖C.J u‖^2 ≤ ‖z‖ * (e * (2 * ‖C.J u‖)) := by
    calc
      _ = ⟪w,C.J u - y⟫ := by rw [inner_sub_right,h1,h2,sub_zero]
      _ ≤ ‖w‖*‖C.J u-y‖ := real_inner_le_norm _ _
      _ ≤ _ := mul_le_mul (F.proj_contract z).2
        (by rw [norm_sub_rev]; exact hn.trans (mul_le_mul_of_nonneg_left hy he))
        (norm_nonneg _) (norm_nonneg _)
  change ‖C.J u‖ ≤ 2*e*‖z‖
  rcases (norm_nonneg (C.J u)).eq_or_lt with h|h
  · rw [← h]; positivity
  exact le_of_mul_le_mul_right (by nlinarith : ‖C.J u‖*‖C.J u‖ ≤ (2*e*‖z‖)*‖C.J u‖) h

theorem projection_bound (C : Comparison L.toLinearMap (energy L) g δ b)
    (hs : 0 ≤ s) (hdim : Module.finrank ℝ K = n)
    (ht : δ + Real.sqrt (b*s) ≤ 1/2) :
    ‖F.proj - sector C.J‖ ≤ 3*(δ + Real.sqrt (b*s)) := by
  let e := δ + Real.sqrt (b*s)
  have he : 0 ≤ e := add_nonneg C.d0 (Real.sqrt_nonneg _)
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by norm_num) he)
  intro z
  have h1 : ‖F.proj z - sector C.J (F.proj z)‖ ≤ e*‖z‖ := by
    refine le_trans (sector_best C.J _ (C.P (combine F.v (F.coeff z)))) ?_
    have hn := F.near C hs (F.coeff z)
    rw [← F.proj_eq] at hn
    exact hn.trans (mul_le_mul_of_nonneg_left (F.proj_contract z).1 he)
  have h2 := F.backward C hs hdim ht z
  rw [map_sub] at h2
  change ‖F.proj z-sector C.J z‖ ≤ 3*e*‖z‖
  have h := norm_sub_le (F.proj z - sector C.J (F.proj z))
    (sector C.J z - sector C.J (F.proj z))
  rw [sub_sub_sub_cancel_right] at h
  refine h.trans ((add_le_add h1 h2).trans ?_)
  unfold e
  exact le_of_eq (by ring)
end Modes
end BridgeSpectrum
