import MassCapacity

/-! Lifting trace vectors with uniformly small excess energy. No assertion of attainment of the continuum infimum is used. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


open scoped RealInnerProductSpace
variable (hn : 3 ≤ n) {T r : ℝ}

def gradientExcess (T r : ℝ) := horizontalSlots hn T - traceGrad hn T r

theorem energy_decompose {a : Coord n} {v : formDomain hn T} (hv : prescribes hn r a v) :
    energy (inclusion hn T) v = traceEnergy hn T r a + ‖gradientExcess hn T r v‖^2 := by
  rw [← slots_sq,gradient_minimum hn hv]
  let W := gradSpace hn T r
  let D := horizontalSlots hn T v
  have hx : gradientExcess hn T r v = (W.orthogonalProjection D : Gradient hn T) := by
    rw [gradientExcess,LinearMap.sub_apply,traceGrad_eq,sub_sub_cancel]
  have ho := (Submodule.mem_orthogonal' W _).mp
    (Submodule.sub_orthogonalProjection_mem_orthogonal D)
    _ (W.orthogonalProjection D).property
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho
  rw [sub_add_cancel] at h
  rw [hx,traceGrad_eq,sq,sq,sq]
  exact h

theorem almost_extension (ht : 0 < T) (hs : n*r^2 < 1/32) {ε : ℝ} (he : 0 < ε)
    (i : Fin n) : ∃ v : formDomain hn T, prescribes hn r (axis i) v ∧
      ‖gradientExcess hn T r v‖^2 ≤ ε := by
  obtain ⟨x,hx⟩ := prescribed_trial hn (r := r) ht (by norm_num : (0:ℝ) < 1/4)
    (by norm_num) (by linarith) i
  obtain ⟨_,⟨v,hv,rfl⟩,hu⟩ := exists_lt_of_csInf_lt
    (show (traceSet hn T r (axis i)).Nonempty from ⟨_,x,hx,rfl⟩)
    (lt_add_of_pos_right (traceEnergy hn T r (axis i)) he)
  change energy (inclusion hn T) v < traceEnergy hn T r (axis i)+ε at hu
  rw [energy_decompose hn hv] at hu
  exact ⟨v,hv,le_of_lt (lt_of_add_lt_add_left hu)⟩

theorem excess_bound (r : ℝ) (v : Fin n → formDomain hn T) (a : Vertices n) :
    ‖gradientExcess hn T r (synthesis v a)‖^2 ≤
      ‖a‖^2 * ∑ i, ‖gradientExcess hn T r (v i)‖^2 := by
  change ‖gradientExcess hn T r (∑ i, a i • v i)‖^2 ≤ _
  rw [map_sum,PiLp.norm_sq_eq_of_L2 (x := a)]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _).trans ?_
  simp only [map_smul,norm_smul]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

theorem extension_space (ht : 0 < T) (hs : n*r^2 < 1/32) {ε : ℝ} (he : 0 < ε) :
    ∃ v : Fin n → formDomain hn T, (∀ i, prescribes hn r (axis i) (v i)) ∧
    ∀ a : Vertices n, energy (inclusion hn T) (synthesis v a) ≤
      (n * traceConductance hn T r + ε)*‖a‖^2 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  choose v hv hu using (almost_extension hn ht hs (div_pos he hn'))
  refine ⟨v,hv,fun a => ?_⟩
  have h : ∑ i, ‖gradientExcess hn T r (v i)‖^2 ≤ ε :=
    (sum_le_sum (s := Finset.univ) (fun i _ => hu i)).trans (by simp [mul_div_cancel₀ _ hn'.ne'])
  have h' := (excess_bound hn r v a).trans (mul_le_mul_of_nonneg_left h (sq_nonneg _))
  rw [energy_decompose hn (prescribed_synthesis hn hv a),← wellTrace,exact_trace hn ht hs,complete_identity]
  nlinarith [mul_nonneg (trace_conductance_nn hn ht hs) (sq_nonneg (total n a))]

end Roots
end MaxwellNetwork
