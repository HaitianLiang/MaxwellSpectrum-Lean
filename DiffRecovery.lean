import DiffTrial

/-! The implicit recovery map is constructed by linear synthesis. Its two comparison bounds follow from single-well tests. -/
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

def trialOrbit (ht : 0 < T) (v : Fin n → formDomain hn T) : Prop :=
  ∀ (σ : Perm n) (i : Fin n),
    pull hn ht σ (inclusion hn T (v i)) = inclusion hn T (v (σ i))

theorem pair_orbit {v : Fin n → formDomain hn T} (hv : trialOrbit hn ht v)
    (σ : Perm n) (i j : Fin n) :
    formPair (inclusion hn T) (v (σ i)) (v (σ j)) =
      formPair (inclusion hn T) (v i) (v j) := by
  obtain ⟨U,hu,_⟩ := domain_symmetry hn ht σ
  have h (k) : v (σ k) = U (v k) :=
    inclusion_inj hn T ((hv σ k).symm.trans (hu (v k)).symm)
  rw [formPair,formPair,h i,h j,hu,hu]
  exact congrArg₂ (· - ·) (U.inner_map_map (v i) (v j))
    (physical_inner hn ht σ (inclusion hn T (v i)) (inclusion hn T (v j)))

theorem trial_exact {v : Fin n → formDomain hn T} (hv : trialOrbit hn ht v)
    (hz : energy (inclusion hn T) (∑ i, v i) = 0) (a : Vertices n) :
    energy (inclusion hn T) (synthesis v a) =
      completeForm n (energy (inclusion hn T) (v (originIndex hn))/((n:ℝ)-1)) a := by
  let B := formPair (inclusion hn T) (v (originIndex hn)) (v (secondIndex hn))
  refine gram_reduction (inclusion hn T) hn v (B := B) ?_ hz a
  intro i j
  by_cases h : i = j
  · subst j
    rw [if_pos rfl,sub_add_cancel]
    have he := pair_orbit hn ht hv (Equiv.swap i (originIndex hn)) i i
    rw [Equiv.swap_apply_left] at he
    rw [← he,formPair,energy,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]
  rw [if_neg (Ne.symm h),zero_add]
  obtain ⟨σ,hi,hj⟩ := pair_permutation (initial_pair hn) h
  have he := pair_orbit hn ht hv σ i j
  rw [hi,hj] at he
  exact he.symm

theorem recovery_energy {v : Fin n → formDomain hn T} (hv : trialOrbit hn ht v)
    {δ : ℝ} (hz : energy (inclusion hn T) (∑ i, v i) = 0)
    (he : energy (inclusion hn T) (v (originIndex hn)) ≤
      (1+δ)*conductanceScale hn T*((n:ℝ)-1)) (a : Vertices n) :
    energy (inclusion hn T) (synthesis v a) ≤
      (1+δ)*completeForm n (conductanceScale hn T) a := by
  rw [trial_exact hn ht hv hz,completeForm,completeForm,← mul_assoc]
  have h : (3:ℝ) ≤ n := by exact_mod_cast hn
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (by linarith : 0 < (n:ℝ)-1)).mpr he)
    (by positivity)

theorem recovery_norm {v : Fin n → formDomain hn T} {r δ : ℝ} (hr : 0 < r) (hs : r ≤ 1/4)
    (he : ∀ i, ‖inclusion hn T (v i) - unitWell hn ht r i‖ ≤ δ/n)
    (a : Vertices n) :
    ‖inclusion hn T (synthesis v a) - wellEmbedding hn ht hr hs a‖ ≤ δ*‖a‖ := by
  change ‖inclusion hn T (∑ i, a i • v i) - ∑ i, a i • unitWell hn ht r i‖ ≤ _
  rw [map_sum,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin n, ‖a‖*(δ/n) := by
      refine sum_le_sum fun i _ => ?_
      rw [map_smul,← smul_sub,norm_smul]
      exact mul_le_mul (PiLp.norm_apply_le a i) (he i) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by
      have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      field_simp
      ring

end Roots
end MaxwellNetwork
