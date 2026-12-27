import PulseAdj

/-! A deterministic likelihood comparison inside a window of radius R. Each block has bounded change of Gaussian action and normalization. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


structure PulseWindow (n : ℕ) (t R K u : ℝ) : Prop where
  time : 0 < t
  radius : 1 ≤ R
  budget : 0 < K
  width : 0 < u
  small : 16*R^2*u + (K+1)*(2*t)*(2*u) ≤ 2*t*(pulseSlope n*t/K)
  cost : ∀ q : Space n, ‖q‖ ≤ R → pulseBudget n t q + 1 ≤ K

theorem pulse_transfer (hn : 3 ≤ n) {t R K u : ℝ} (H : PulseWindow n t R K u)
    {M N : Sym} (hm : good M) (hn' : good N) (hd : M.a + M.d = 1) {q p : Point}
    (hx : pulseMark n t M q ≤ K) (he : |N.det - M.det| ≤ 2*u)
    (ha : pulseAction t N p * (2*t) * N.det - pulseAction t M q * (2*t) * M.det ≤ 16*R^2*u) :
    N.det ≤ 2*M.det ∧ pulseAction t N p ≤ pulseAction t M q + 1 := by
  have ht := H.time
  have hu := H.width
  have hk := H.budget
  have hs := pulseSlope_pos hn
  have hm' := hm.2.2
  have hp := pulseAction_nn ht hm hd q
  have h₁ : pulseSlope n*t/K ≤ M.det := by
    rw [div_le_iff₀ hk,mul_comm M.det,← div_le_iff₀ hm',div_eq_mul_inv]
    exact le_trans (le_add_of_nonneg_right hp) hx
  have h₂ : pulseAction t M q ≤ K :=
    (le_add_of_nonneg_left (show 0 ≤ pulseSlope n*t*M.det⁻¹ by positivity)).trans hx
  have h₃ := H.small.trans (mul_le_mul_of_nonneg_left h₁ (by positivity))
  have h₄ : 2*u ≤ M.det := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*t by positivity)
    linarith only [h₃,show 0 ≤ K*(2*t)*(2*u) by positivity,show 0 ≤ 16*R^2*u by positivity]
  obtain ⟨he₁,he₂⟩ := abs_le.mp he
  constructor
  · linarith
  have h₅ := mul_le_mul_of_nonneg_left (show M.det-N.det ≤ 2*u by linarith)
    (show 0 ≤ (pulseAction t M q+1)*(2*t) by positivity)
  have h₆ := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ 2*t*(2*u) by positivity)
  apply le_of_mul_le_mul_right _ (mul_pos (show 0 < 2*t by positivity) hn'.2.2)
  linarith only [ha,h₃,h₅,h₆]

theorem pulse_ratio {t : ℝ} (ht : 0 < t) {M N : Sym} (hm : good M) (hn' : good N)
    {q p : Point} (hd : N.det ≤ 2*M.det) (ha : pulseAction t N p ≤ pulseAction t M q + 1) :
    Sew.spatial (2*t) M q.1 q.2 ≤ ENNReal.ofReal (2*exp 1) * Sew.spatial (2*t) N p.1 p.2 := by
  have hm' := hm.2.2
  have hn'' := hn'.2.2
  have hs : √N.det ≤ 2*√M.det := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity,by rw [mul_pow,sq_sqrt hm'.le]; linarith⟩
  rw [Sew.spatial,Sew.spatial,ENNReal.ofReal_mul (by norm_num),mul_mul_mul_comm,
    ← ENNReal.ofReal_mul (show (0:ℝ) ≤ 2 by norm_num),← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_))
  · rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ π*(2*t) by positivity)]
  unfold pulseAction at ha
  rw [neg_div,neg_div]
  linarith

end Roots
end MaxwellNetwork
