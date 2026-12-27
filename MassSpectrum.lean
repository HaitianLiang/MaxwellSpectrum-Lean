import MassExponent

/-! Logarithmic asymptotics for every nonconstant trace level, simultaneously for moving indices. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


variable (hn : 3 ≤ n) {r : ℝ}

theorem trace_one_pos (hr : 0 < r) (hs : n*r^2 < 1/32) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, 0 < traceEnergy hn T r (axis (originIndex hn)) :=
  (trace_one_lower hn hr hs (by norm_num : (1:ℝ)/4 < 1)).mono
    fun _ h => (exp_pos _).trans_le h

theorem trace_conductance_pos (hr : 0 < r) (hs : n*r^2 < 1/32) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, 0 < traceConductance hn T r := by
  have hh : (3:ℝ) ≤ n := by exact_mod_cast hn
  exact (trace_one_pos hn hr hs).mono fun _ h => div_pos h (by linarith)

theorem trace_logarithm (hr : 0 < r) (hs : n*r^2 < 1/32) :
    Tendsto (fun T => T * log (traceConductance hn T r)) (𝓝[>] 0) (𝓝 (-(1/4))) := by
  have hh : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < ((n:ℝ)-1)⁻¹ := inv_pos.mpr (by linarith)
  simpa only [traceConductance,div_eq_inv_mul] using
    log_scale hp (trace_one_pos hn hr hs) (trace_one_log hn hr hs)

theorem trace_spectrum (hr : 0 < r) (hs : n*r^2 < 1/32) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, 0 < traceConductance hn T r ∧
      (∀ a : Vertices n, wellTrace hn T r a =
        traceConductance hn T r * ((∑ i, ∑ j, (a i - a j)^2)/2)) ∧
      ∀ k : ℕ, 2 ≤ k → k ≤ n →
        level LinearMap.id (wellTrace hn T r) k = n * traceConductance hn T r := by
  filter_upwards [self_mem_nhdsWithin,trace_conductance_pos hn hr hs] with T ht hp
  have ht' : 0 < T := ht
  exact ⟨hp,fun a => congrFun (exact_trace hn ht' hs) a,fun _ hk hk' => trace_level hn ht' hs hk hk'⟩

theorem trace_spectrum_log (hr : 0 < r) (hs : n*r^2 < 1/32) {k : ℝ → ℕ}
    (hk : ∀ᶠ T : ℝ in 𝓝[>] 0, 2 ≤ k T ∧ k T ≤ n) :
    Tendsto (fun T => T * log (level LinearMap.id (wellTrace hn T r) (k T)))
      (𝓝[>] 0) (𝓝 (-(1/4))) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  refine (log_scale hn' (trace_conductance_pos hn hr hs) (trace_logarithm hn hr hs)).congr' ?_
  filter_upwards [trace_spectrum hn hr hs,hk] with T h hT
  rw [h.2.2 _ hT.1 hT.2]

theorem prescribed_log (hr : 0 < r) (hs : n*r^2 < 1/32) (a : Vertices n)
    {i j : Fin n} (hij : a i ≠ a j) :
    Tendsto (fun T => T * log (wellTrace hn T r a)) (𝓝[>] 0) (𝓝 (-(1/4))) := by
  have he : 0 < (∑ k, ∑ l, (a k - a l)^2)/2 := by
    apply half_pos
    apply lt_of_lt_of_le _ (single_le_sum (f := fun k => ∑ l, (a k-a l)^2)
      (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
    exact (sq_pos_of_ne_zero (sub_ne_zero.mpr hij)).trans_le
      (single_le_sum (f := fun l => (a i-a l)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
  refine (log_scale he (trace_conductance_pos hn hr hs) (trace_logarithm hn hr hs)).congr' ?_
  filter_upwards [trace_spectrum hn hr hs] with T h
  rw [h.2.1,mul_comm _ (traceConductance _ _ _)]

end Roots
end MaxwellNetwork
