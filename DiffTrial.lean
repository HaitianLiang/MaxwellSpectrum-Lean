import DiffBasis

/-! A permutation orbit of recovery functions reduces the entire upper form estimate to a single diagonal energy and a zero-energy sum. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


open scoped RealInnerProductSpace

variable {D H : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] (L : D →L[ℝ] H)

def formPair (u v : D) := ⟪u,v⟫ - ⟪L u,L v⟫

theorem trial_energy (v : Fin n → D) (a : Vertices n) :
    energy L (synthesis v a) = ∑ i, ∑ j, a i * a j * formPair L (v i) (v j) := by
  change energy L (∑ i, a i • v i) = _
  rw [energy,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,map_sum]
  simp only [sum_inner,inner_sum,map_smul,real_inner_smul_left,real_inner_smul_right,
    ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  refine sum_congr rfl fun j _ => ?_
  unfold formPair
  rw [real_inner_comm (v i) (v j),real_inner_comm (L (v i)) (L (v j))]
  ring

theorem uniform_gram (v : Fin n → D) {A B : ℝ}
    (h : ∀ i j, formPair L (v i) (v j) = (if j=i then A-B else 0) + B)
    (a : Vertices n) :
    energy L (synthesis v a) = (A-B)*‖a‖^2 + B*(total n a)^2 := by
  rw [trial_energy]
  have row (i : Fin n) : (∑ j, a i*a j*formPair L (v i) (v j)) =
      (A-B)*(a i)^2 + B*a i*total n a := by
    simp only [h,mul_add,sum_add_distrib,mul_ite,mul_zero,sum_ite_eq',Finset.mem_univ,
      if_true,← sum_mul,← mul_sum,total,LinearMap.coe_mk,AddHom.coe_mk]
    ring
  simp_rw [row]
  rw [sum_add_distrib,← mul_sum,← sum_mul,← mul_sum]
  have he : ‖a‖^2 = ∑ i, (a i)^2 := by
    simp [PiLp.norm_sq_eq_of_L2,Real.norm_eq_abs]
  rw [he]
  change _ + B*(total n a)*total n a = _
  ring

theorem gram_reduction (hn : 3 ≤ n) (v : Fin n → D) {A B : ℝ}
    (h : ∀ i j, formPair L (v i) (v j) = (if j=i then A-B else 0) + B)
    (hz : energy L (∑ i, v i) = 0) (a : Vertices n) :
    energy L (synthesis v a) = completeForm n (A/((n:ℝ)-1)) a := by
  let e := (WithLp.equiv 2 (Fin n → ℝ)).symm (fun _ => 1)
  have he (i : Fin n) : e i = 1 := rfl
  have hs : synthesis v e = ∑ i, v i := by
    change (∑ i, e i • v i) = _
    simp [he]
  have hm : ‖e‖^2 = n := by
    change ‖(e : Vertices n)‖^2 = _
    simp [PiLp.norm_sq_eq_of_L2,he]
  have ht : total n e = n := by simp [total,he]
  have hg := uniform_gram L v h e
  rw [hs,hz,hm,ht] at hg
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have hk : A + ((n:ℝ)-1)*B = 0 :=
    (mul_eq_zero.mp (show (n:ℝ)*(A+(n-1)*B) = 0 by linarith)).resolve_left hp.ne'
  have hu : A/((n:ℝ)-1) = -B := (div_eq_iff (by linarith : (n:ℝ)-1 ≠ 0)).mpr (by linarith)
  rw [uniform_gram L v h,complete_identity,hu,show A-B = -B*n by linarith]
  ring

end Roots
end MaxwellNetwork
