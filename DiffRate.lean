import DiffTests

/-! Sharp asymptotics under core estimates. No identifications among the moving Hilbert spaces are needed. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


theorem tested_rate (hn : 3 ≤ n) {δ b r : ℝ → ℝ} {j : ℝ → ℕ}
    (hE : ∀ᶠ T : ℝ in 𝓝[>] 0, ∃ ht : 0 < T, Nonempty (Estimates hn ht (r T) (δ T) (b T)))
    (hi : ∀ᶠ T : ℝ in 𝓝[>] 0, 1 ≤ j T ∧ j T < n)
    (hd : Tendsto δ (𝓝[>] 0) (𝓝 0))
    (hb : Tendsto (fun T => b T * (n * conductanceScale hn T)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun T => lowValue (inclusion hn T) (j T)/(n*conductanceScale hn T))
      (𝓝[>] 0) (𝓝 1) := by
  let l := 𝓝[>] (0:ℝ)
  let v := fun T => (n:ℝ) * conductanceScale hn T
  let t := fun T => δ T + Real.sqrt (b T * v T)
  have ht : Tendsto t l (𝓝 0) := by simpa [t,v] using hd.add hb.sqrt
  have hup : Tendsto (fun T => BridgeSpectrum.gain (δ T)) l (𝓝 1) := by
    have cc : ContinuousAt BridgeSpectrum.gain 0 := by
      unfold BridgeSpectrum.gain
      fun_prop (disch := norm_num)
    simpa [BridgeSpectrum.gain,Function.comp_def] using cc.tendsto.comp hd
  have hlo : Tendsto (fun T => retain (t T)) l (𝓝 1) := by
    have cc : ContinuousAt retain 0 := by
      unfold retain
      fun_prop (disch := norm_num)
    simpa [retain,Function.comp_def] using cc.tendsto.comp ht
  have hr : ∀ᶠ T in l, retain (t T) ≤ lowValue (inclusion hn T) (j T) / v T ∧
      lowValue (inclusion hn T) (j T) / v T ≤ BridgeSpectrum.gain (δ T) := by
    filter_upwards [hE,hi,ht.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/8))]
      with T ⟨hT,⟨E⟩⟩ hj hm
    have hs : 0 < conductanceScale hn T := scale_pos (geometricAlpha_pos hn) hT
    have hp : 0 < v T := mul_pos (by exact_mod_cast (show 0<n by omega)) hs
    have hdt : δ T ≤ t T := le_add_of_nonneg_right (Real.sqrt_nonneg _)
    have hs' : b T*v T ≤ t T ^ 2 := by
      calc
        _ = Real.sqrt (b T * v T)^2 := (Real.sq_sqrt (mul_pos E.loss hp).le).symm
        _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_add_of_nonneg_left E.small) _
    have hk : j T + 1 ≤ n := hj.2
    have he : level LinearMap.id (completeForm n (conductanceScale hn T)) (j T+1) = v T :=
      graph_level hs.le (by omega) hk
    obtain ⟨_,hl,hu⟩ := (fromTests E).comparison hdt hm ⟨_,graph_trial hs.le hk⟩
      (by rw [he]; exact hs')
    rw [he] at hl hu
    exact ⟨(le_div_iff₀ hp).mpr hl,(div_le_iff₀ hp).mpr hu⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup
    (hr.mono fun _ h => h.1) (hr.mono fun _ h => h.2)

theorem tested_band (hn : 3 ≤ n) {δ b r : ℝ → ℝ}
    (hE : ∀ᶠ T : ℝ in 𝓝[>] 0, ∃ ht : 0 < T, Nonempty (Estimates hn ht (r T) (δ T) (b T)))
    (hd : Tendsto δ (𝓝[>] 0) (𝓝 0))
    (hb : Tendsto (fun T => b T * (n * conductanceScale hn T)) (𝓝[>] 0) (𝓝 0)) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, lowValue (inclusion hn T) 0 = 0 ∧
      0 < lowValue (inclusion hn T) 1 ∧
      (∀ j : Fin n, 0 < j.val → lowValue (inclusion hn T) j.val = lowValue (inclusion hn T) 1) ∧
      Module.finrank ℝ (weakSpace (inclusion hn T) (lowValue (inclusion hn T) 1)) = n - 1 ∧
      (∀ s x, WeakMode (inclusion hn T) s x → x ≠ 0 → 0 < s → s ≤ 1/(4*b T) →
        s = lowValue (inclusion hn T) 1) := by
  filter_upwards [hE,hd.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/8)),
    hb.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/64))] with T ⟨ht,⟨E⟩⟩ hd' hb'
  exact ⟨graph_first (fromTests E) (by omega) (hd'.trans_lt (by norm_num)),
    tested_multiplicity E hd' hb'⟩

end Roots
end MaxwellNetwork
