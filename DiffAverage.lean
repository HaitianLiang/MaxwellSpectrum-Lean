import DiffSingle

/-! Centering a permutation orbit and replacing its mean by a constant costs no energy. -/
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

def trialAvg (v : Fin n → D) := (n:ℝ)⁻¹ • ∑ i, v i

theorem avg_invariant {v : Fin n → D} {σ : Perm n} (U : D →ₗᵢ[ℝ] D)
    (hu : ∀ i, U (v i) = v (σ i)) : U (trialAvg v) = trialAvg v := by
  rw [trialAvg,map_smul,map_sum]
  simp_rw [hu]
  rw [Equiv.sum_comp σ v]

theorem avg_inner (v : Fin n → D)
    (hv : ∀ σ : Perm n, ∃ U : D →ₗᵢ[ℝ] D, ∀ i, U (v i) = v (σ i)) (i : Fin n) :
    ⟪v i,trialAvg v⟫ = ‖trialAvg v‖^2 := by
  have h (j : Fin n) : ⟪v j,trialAvg v⟫ = ⟪v i,trialAvg v⟫ := by
    obtain ⟨U,hu⟩ := hv (Equiv.swap i j)
    have e := U.inner_map_map (v i) (trialAvg v)
    rw [hu,Equiv.swap_apply_left,avg_invariant U hu] at e
    exact e
  have hp : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 from Nat.ne_of_gt (Fin.pos i))
  rw [← real_inner_self_eq_norm_sq]
  conv_rhs => lhs; rw [trialAvg]
  rw [real_inner_smul_left,sum_inner]
  simp_rw [h]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,inv_mul_cancel_left₀ hp]

variable (hn : 3 ≤ n) {T : ℝ} (ht : 0 < T)

theorem norm_center_avg {x y : D} (h : ⟪x,y⟫ = ‖y‖^2) : ‖x-y‖^2 = ‖x‖^2 - ‖y‖^2 := by
  rw [norm_sub_sq_real,h]
  ring

theorem centered_energy {v : Fin n → formDomain hn T} (hv : trialOrbit hn ht v)
    (i : Fin n) :
    energy (inclusion hn T) (v i - trialAvg v) =
      energy (inclusion hn T) (v i) - energy (inclusion hn T) (trialAvg v) := by
  let L := inclusion hn T
  have h₁ := avg_inner v (by
    intro σ
    obtain ⟨U,hu,_⟩ := domain_symmetry hn ht σ
    refine ⟨U.toLinearIsometry,fun j => inclusion_inj hn T ?_⟩
    exact (hu (v j)).trans (hv σ j)) i
  have h₂ : ⟪L (v i),L (trialAvg v)⟫ = ‖L (trialAvg v)‖^2 := by
    have ha : L (trialAvg v) = trialAvg (L ∘ v) := by rw [trialAvg,map_smul,map_sum]; rfl
    rw [ha]
    exact avg_inner (L ∘ v) (fun σ => ⟨pull hn ht σ,hv σ⟩) i
  change energy L (v i - trialAvg v) = energy L (v i) - energy L (trialAvg v)
  simp only [energy,map_sub,norm_center_avg h₁,norm_center_avg h₂]
  ring

theorem add_constant_energy (a : ℝ) (x : formDomain hn T) :
    energy (inclusion hn T) (x + a • constantMode hn ht) = energy (inclusion hn T) x := by
  rw [energy_formula,energy_formula]
  exact sum_congr rfl fun u _ => by
    change ‖x.val (some u) + a • (0 : Physical hn T)‖^2 = _
    rw [smul_zero,add_zero]

def adjusted (a : ℝ) (v : Fin n → formDomain hn T) (i : Fin n) :=
  v i - trialAvg v + a • constantMode hn ht

theorem adjusted_orbit (a : ℝ) {v : Fin n → formDomain hn T}
    (hv : trialOrbit hn ht v) : trialOrbit hn ht (adjusted hn ht a v) := by
  intro σ i
  have h : pull hn ht σ (inclusion hn T (trialAvg v)) = inclusion hn T (trialAvg v) := by
    simp only [trialAvg,map_smul,map_sum,hv σ]
    rw [Equiv.sum_comp σ (fun j => inclusion hn T (v j))]
  simp only [adjusted,map_add,map_sub,map_smul,constant_value,unitMass_perm,h,hv σ]

theorem adjusted_flat (a : ℝ) (v : Fin n → formDomain hn T) :
    energy (inclusion hn T) (∑ i, adjusted hn ht a v i) = 0 := by
  have hp : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have h : ∑ i, adjusted hn ht a v i = 0 + ((n:ℝ)*a) • constantMode hn ht := by
    simp only [adjusted,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ,trialAvg,smul_smul,mul_inv_cancel₀ hp,one_smul,sub_self]
  rw [h,add_constant_energy,energy]
  simp

end Roots
end MaxwellNetwork
