import MassOrbit

/-! Exact complete-graph identity derived from a continuum infimum over extensions, for every positive temperature. -/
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

def traceConductance (T r : ℝ) :=
  traceEnergy hn T r (axis (originIndex hn)) / ((n:ℝ)-1)

def wellTrace (T r : ℝ) (x : Vertices n) : ℝ := traceEnergy hn T r (fun i => x i)

theorem exact_trace_of_family (ht : 0 < T) {v : Fin n → formDomain hn T}
    (hv : ∀ i, prescribes hn r (axis i) (v i)) (a : Vertices n) :
    wellTrace hn T r a = completeForm n (traceConductance hn T r) a := by
  let D := traceGrad hn T r
  let w := fun i => D (v i)
  let L := (0 : Gradient hn T →L[ℝ] ℝ)
  have hz : energy L (∑ i, w i) = 0 := by
    have hb := prescribed_sum hn hv Finset.univ
    have he : ∑ i : Fin n, axis i = (fun _ => (1:ℝ)) := by
      ext j
      simp [sum_apply,axis]
    rw [he] at hb
    have h := trace_const hn ht r
    rw [gradient_minimum hn hb,map_sum] at h
    simpa [energy,L,w,D] using h
  let A := traceEnergy hn T r (axis (originIndex hn))
  let B : ℝ := ⟪w (originIndex hn),w (secondIndex hn)⟫
  have hgram (i j : Fin n) : formPair L (w i) (w j) = (if j=i then A-B else 0) + B := by
    simp only [formPair,L,ContinuousLinearMap.zero_apply,inner_zero_left,sub_zero]
    by_cases h : i = j
    · subst j
      rw [if_pos rfl,sub_add_cancel,real_inner_self_eq_norm_sq]
      have he := trace_diag hn ht hv (Equiv.swap i (originIndex hn)) i
      rw [Equiv.swap_apply_left,← gradient_minimum hn (hv _)] at he
      exact he.symm
    rw [if_neg (Ne.symm h),zero_add]
    obtain ⟨σ,hi,hj⟩ := pair_permutation (initial_pair hn) h
    have he := trace_gram hn ht hv σ i j
    rw [hi,hj] at he
    exact he.symm
  have h := gram_reduction L hn w hgram hz a
  simp only [energy,L,ContinuousLinearMap.zero_apply,norm_zero,zero_pow (by decide : 2 ≠ 0),sub_zero] at h
  rw [wellTrace,gradient_minimum hn (prescribed_synthesis hn hv a)]
  have he : D (synthesis v a) = synthesis w a := by
    change D (∑ i, a i • v i) = ∑ i, a i • D (v i)
    rw [map_sum]
    exact sum_congr rfl (fun i _ => map_smul D _ _)
  exact (congrArg (fun z => ‖z‖^2) he).trans h

theorem exact_trace (ht : 0 < T) (hs : n*r^2 < 1/32) :
    wellTrace hn T r = completeForm n (traceConductance hn T r) := by
  choose v hv using (prescribed_trial hn (r := r) ht (by norm_num : (0:ℝ) < 1/4)
    (by norm_num) (by linarith))
  exact funext (exact_trace_of_family hn ht hv)

theorem trace_conductance_nn (ht : 0 < T) (hs : n*r^2 < 1/32) :
    0 ≤ traceConductance hn T r := by
  obtain ⟨v,hv⟩ := prescribed_trial hn (r := r) ht (by norm_num : (0:ℝ) < 1/4)
    (by norm_num) (by linarith) (originIndex hn)
  rw [traceConductance,gradient_minimum hn hv]
  have hh : (3:ℝ) ≤ n := by exact_mod_cast hn
  exact div_nonneg (sq_nonneg _) (by linarith)

theorem trace_level (ht : 0 < T) (hs : n*r^2 < 1/32) {k : ℕ} (hk : 2 ≤ k) (hk' : k ≤ n) :
    level LinearMap.id (wellTrace hn T r) k = n * traceConductance hn T r := by
  rw [exact_trace hn ht hs]
  exact graph_level (trace_conductance_nn hn ht hs) hk hk'

end Roots
end MaxwellNetwork
