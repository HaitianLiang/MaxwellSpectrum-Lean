import MassSpectrum

/-! Two-terminal capacity in the full closed form, leaving every other well completely unconstrained. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


variable (hn : 3 ≤ n) {r u : ℝ} {i j : Fin n}

def terminalCosts (T r : ℝ) (i j : Fin n) : Set ℝ :=
  {e | ∃ v : formDomain hn T, boundaryData hn r i 1 (inclusion hn T v) ∧
    boundaryData hn r j 0 (inclusion hn T v) ∧ energy (inclusion hn T) v = e}

def terminalCapacity (T r : ℝ) (i j : Fin n) := sInf (terminalCosts hn T r i j)

theorem terminal_subset (T r : ℝ) (hij : i ≠ j) :
    traceSet hn T r (axis i) ⊆ terminalCosts hn T r i j := by
  rintro _ ⟨v,hv,rfl⟩
  exact ⟨v,by simpa [axis] using hv i,by simpa [axis,hij.symm] using hv j,rfl⟩

theorem terminal_upper {T : ℝ} (ht : 0 < T) (hs : n*r^2 < 1/32) (hij : i ≠ j) :
    terminalCapacity hn T r i j ≤ traceEnergy hn T r (axis (originIndex hn)) := by
  obtain ⟨v,hv⟩ := prescribed_trial hn (r := r) ht (by norm_num : (0:ℝ) < 1/4)
    (by norm_num) (by linarith) i
  rw [trace_permutation hn ht r (Equiv.swap i (originIndex hn)) (a := axis i)
    (b := axis (originIndex hn)) (by
      intro k
      have hh : Equiv.swap i (originIndex hn) k = Equiv.swap i (originIndex hn) i ↔ k = i :=
        (Equiv.swap i (originIndex hn)).injective.eq_iff
      rw [Equiv.swap_apply_left] at hh
      simp [axis,hh])]
  exact csInf_le_csInf ⟨0,by rintro _ ⟨w,_,_,rfl⟩; exact energy_positive hn T w⟩
    ⟨_,v,hv,rfl⟩ (terminal_subset hn T r hij)

theorem terminal_lower (hr : 0 < r) (hs : n*r^2 < 1/32) (hij : i ≠ j) (hu : 1/4 < u) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, exp (-u/T) ≤ terminalCapacity hn T r i j := by
  filter_upwards [self_mem_nhdsWithin,trace_exponential hn hr hu hij] with T ht h
  obtain ⟨v,hv⟩ := prescribed_trial hn (r := r) ht (by norm_num : (0:ℝ) < 1/4)
    (by norm_num) (by linarith) i
  refine le_csInf ⟨_,terminal_subset hn T r hij ⟨_,hv,rfl⟩⟩ ?_
  rintro _ ⟨w,hi,hj,rfl⟩
  simpa using h w 1 0 hi hj

theorem terminal_log (hr : 0 < r) (hs : n*r^2 < 1/32) (hij : i ≠ j) :
    Tendsto (fun T => T * log (terminalCapacity hn T r i j)) (𝓝[>] 0) (𝓝 (-(1/4))) := by
  apply barrier_log_law (fun _ => terminal_lower hn hr hs hij)
  intro v hv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (trace_one_upper hn hs hv) ?_ ?_
  · filter_upwards [terminal_lower hn hr hs hij (by norm_num : (1:ℝ)/4 < 1)] with T h
    exact mul_nonneg (exp_pos _).le ((exp_pos _).le.trans h)
  filter_upwards [self_mem_nhdsWithin] with T ht
  exact mul_le_mul_of_nonneg_left (terminal_upper hn ht hs hij) (exp_pos _).le

end Roots
end MaxwellNetwork
