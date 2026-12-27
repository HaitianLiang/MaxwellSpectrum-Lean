import DiffAdjust

/-! A single smooth upper trial, localization and a lower inequality imply the full comparison, with explicit loss 3 n δ. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


variable (hn : 3 ≤ n) {T r δ b : ℝ}

theorem scalar_estimates (ht : 0 < T) (h : SmoothBounds hn T r δ b) :
    Nonempty (Estimates hn ht r (3*δ*n) b) := by
  obtain ⟨v,hv,hc⟩ := single_orbit hn ht (scalar_candidate hn ht h)
  let a := massCoeff hn ht r
  have hp : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0:ℝ) < n := by linarith
  have hd : δ ≤ 3*δ*n := by nlinarith [h.small]
  refine ⟨⟨h.radius,h.disjoint,h.small.trans hd,h.loss,?_,?_,
    adjusted hn ht a v,adjusted_orbit hn ht a hv,adjusted_flat hn ht a v,?_,?_⟩⟩
  · intro w hw
    exact (scalar_local hn ht h w hw).trans (add_le_add
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h.small hd 2) (sq_nonneg _)) le_rfl)
  · intro w hw
    exact (scalar_lower hn ht h w hw).trans (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl hd) (sum_nonneg fun _ _ => sq_nonneg _))
  · rw [mul_div_cancel_right₀ _ hn₀.ne']
    exact adjusted_error hn ht h (fun i => (hc i).1) _
  · rw [adjusted,add_constant_energy,centered_energy hn ht hv]
    have hh : 0 < conductanceScale hn T := scale_pos (geometricAlpha_pos hn) ht
    exact (sub_le_self _ (energy_positive _ _ _)).trans ((hc _).2.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (add_le_add le_rfl hd)
        hh.le) (by linarith)))

theorem scalar_multiplicity (ht : 0 < T) (h : SmoothBounds hn T r δ b)
    (hd : 3*δ*n ≤ 1/8) (hb : b*(n*conductanceScale hn T) ≤ 1/64) :
    0 < physicalGap hn T ∧
    (∀ j : Fin n, 0 < j.val → lowValue (inclusion hn T) j.val = physicalGap hn T) ∧
    Module.finrank ℝ (weakSpace (inclusion hn T) (physicalGap hn T)) = n - 1 ∧
    (∀ s x, WeakMode (inclusion hn T) s x → x ≠ 0 → 0 < s → s ≤ 1/(4*b) →
      s = physicalGap hn T) := by
  rw [gap_value hn ht]
  obtain ⟨E⟩ := scalar_estimates hn ht h
  exact tested_multiplicity E hd hb

theorem scalar_rate {δ b r : ℝ → ℝ}
    (h : ∀ᶠ T : ℝ in 𝓝[>] 0, SmoothBounds hn T (r T) (δ T) (b T))
    (hd : Tendsto δ (𝓝[>] 0) (𝓝 0))
    (hb : Tendsto (fun T => b T * (n * conductanceScale hn T)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun T => physicalGap hn T /
      (n * (geometricAlpha hn * T ^ (-(3:ℝ)/2) * Real.exp (-(1:ℝ)/(4*T)))))
      (𝓝[>] 0) (𝓝 1) := by
  have he : Tendsto (fun T => 3*δ T*n) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hd.const_mul 3).mul_const (n:ℝ)
  refine rates_asymptotic hn (r := r) ?_ he hb
  filter_upwards [h,self_mem_nhdsWithin] with T hT hp
  exact ⟨hp,scalar_estimates hn hp hT⟩

end Roots
end MaxwellNetwork
