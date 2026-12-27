import DiffShift

/-! A two-inequality criterion for strict positivity with a quantitative lower bound. No recovery trial or asymptotic assumptions enter. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


theorem two_bounds {s δ b v m p E : ℝ} (hs : 0 < s) (hd : 0 ≤ δ) (hd' : δ < 1)
    (hb : 0 ≤ b) (hv : v ≤ m) (h₁ : m - p ≤ δ^2*m + b*E) (h₂ : s*p ≤ (1+δ)*E) :
    ((1-δ^2)*s / (1+δ+b*s)) * v ≤ E := by
  have hpos : 0 < 1-δ^2 := by nlinarith
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : 0 < 1+δ+b*s)).mpr
  exact (mul_le_mul_of_nonneg_left hv (mul_pos hpos hs).le).trans
    (by linarith [mul_le_mul_of_nonneg_left h₁ hs.le])

theorem positive_from_two (hn : 3 ≤ n) {T r δ b c : ℝ}
    (ht : 0 < T) (hr : 0 < r) (hd : 0 ≤ δ) (hd' : δ < 1) (hb : 0 ≤ b) (hc : 0 < c)
    (h₁ : ∀ f, testClass f → secondMoment hn T f - ‖scores hn T r f‖^2 ≤
      δ^2 * secondMoment hn T f + b * physicalEnergy hn T f)
    (h₂ : ∀ f, testClass f → completeForm n c (scores hn T r f) ≤
      (1+δ) * physicalEnergy hn T f) :
    0 < (1-δ^2) * (n*c) / (1+δ+b*(n*c)) ∧
      (1-δ^2) * (n*c) / (1+δ+b*(n*c)) ≤ physicalGap hn T := by
  have hs : 0 < n*c := mul_pos (by exact_mod_cast (show 0 < n by omega)) hc
  have hpos : 0 < 1-δ^2 := by nlinarith
  refine ⟨by positivity,?_⟩
  rw [gap_value hn ht]
  apply (domain_optimal hn ht).2
  intro x
  obtain ⟨y,hy,he,hv⟩ := center_on_wells hn ht hr x
  rw [← he]
  apply two_bounds (p := ‖scoreMap hn ht r y.val‖^2) hs hd hd' hb hv
  · have h := extend_test hn
      (a := fun v => ‖valueMap hn T v‖^2 - ‖scoreMap hn ht r v‖^2)
      (b := fun v => δ^2 * ‖valueMap hn T v‖^2 + b * jetCost hn v)
      (by fun_prop) (by have := cost_continuous hn T; fun_prop) (by
        rintro v ⟨f,hf,hw⟩
        dsimp only
        rw [test_energy hn hw,moment_eq hn hw,scores_eq hn ht r hw]
        exact h₁ f hf) y
    rw [energy_formula]
    exact h
  · have h := extend_lower hn ht (r := r) (δ := δ) (b := c) (by
      rintro v ⟨f,hf,hw⟩
      rw [test_energy hn hw,scores_eq hn ht r hw]
      exact h₂ f hf) y
    rw [complete_identity,hy,zero_pow (by decide : 2 ≠ 0),sub_zero,← mul_assoc,mul_comm c] at h
    exact h

end Roots
end MaxwellNetwork
