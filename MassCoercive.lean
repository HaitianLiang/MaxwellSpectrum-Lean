import MassProjected

/-! An unconditional lower estimate with the exact L² projection defect, directly on the full form domain. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


variable (hn : 3 ≤ n) {r u : ℝ}

theorem discounted_all (hr : 0 < r) (hs : r ≤ 1/4) (hu : 1/4 < u) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, ∀ (ht : 0 < T) (x : formDomain hn T),
      completeForm n (exp (-u/T)) (scoreMap hn ht r x.val) ≤
        ((n:ℝ)^2/2) * discountedCost hn T r ht x := by
  have h : ∀ᶠ T : ℝ in 𝓝[>] 0, ∀ i j : Fin n, ∀ (ht : 0 < T) (x : formDomain hn T),
      exp (-u/T) * (scoreMap hn ht r x.val i - scoreMap hn ht r x.val j)^2 ≤
        discountedCost hn T r ht x :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => discounted_pair hn hr hs hu i j
  filter_upwards [h] with T hT
  intro ht x
  rw [completeForm,← mul_div_assoc,mul_sum]
  simp_rw [mul_sum]
  have hh := sum_le_sum (s := Finset.univ) (fun i _ =>
    sum_le_sum (s := Finset.univ) (fun j _ => hT i j ht x))
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  exact (div_le_div_of_nonneg_right hh (by norm_num : (0:ℝ) ≤ 2)).trans (le_of_eq (by ring))

theorem discounted_centered (hr : 0 < r) (hs : r ≤ 1/4) (hu : 1/4 < u) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, ∀ (ht : 0 < T) (x : formDomain hn T),
      total n (scoreMap hn ht r x.val) = 0 →
      exp (-u/T) * ‖scoreMap hn ht r x.val‖^2 ≤
        ((n:ℝ)/2) * discountedCost hn T r ht x := by
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  filter_upwards [discounted_all hn hr hs hu] with T h
  intro ht x hx
  have hh := h ht x
  rw [complete_identity,hx,zero_pow (by decide : 2 ≠ 0),sub_zero] at hh
  apply le_of_mul_le_mul_left _ hp
  convert hh using 1 <;> ring

/-- A single remaining localization estimate on the original smooth tests. -/
def Localizes (T r δ : ℝ) : Prop :=
  ∀ f, testClass f →
    secondMoment hn T f - ‖scores hn T r f‖^2 ≤
      exp (-δ/T) * secondMoment hn T f + exp ((1/4-δ)/T) * physicalEnergy hn T f

theorem localizes_domain {T δ : ℝ} (ht : 0 < T) (h : Localizes hn T r δ) (x : formDomain hn T) :
    ‖inclusion hn T x‖^2 - ‖scoreMap hn ht r x.val‖^2 ≤
      exp (-δ/T) * ‖inclusion hn T x‖^2 + exp ((1/4-δ)/T) * energy (inclusion hn T) x := by
  rw [energy_formula]
  exact extend_test hn (a := fun v => ‖valueMap hn T v‖^2 - ‖scoreMap hn ht r v‖^2)
    (b := fun v => exp (-δ/T) * ‖valueMap hn T v‖^2 + exp ((1/4-δ)/T) * jetCost hn v)
    (by fun_prop) (by have := cost_continuous hn T; fun_prop) (by
      rintro v ⟨f,hf,hv⟩
      dsimp only
      rw [moment_eq hn hv,scores_eq hn ht r hv,test_energy hn hv]
      exact h f hf) x

end Roots
end MaxwellNetwork
