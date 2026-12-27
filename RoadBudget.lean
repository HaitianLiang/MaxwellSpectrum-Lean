import SectorIntegralBound

/-! Absorb the polynomial loss of the two sector comparisons into an arbitrary positive exponential. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
namespace Trial
open Pair
open Sew Sew.Regularity
open scoped ENNReal

variable {ι : Type*} {l : Filter ι} {T : ι → ℝ} {s : ℝ}

theorem small_power (ht : Tendsto T l (𝓝[>] 0)) (hs : 0 < s) (C : ℝ) :
    ∀ᶠ i in l, C ≤ exp (s/T i)*T i := by
  obtain ⟨h,hp⟩ := tendsto_nhdsWithin_iff.mp ht
  have hv := h.const_mul C
  rw [mul_zero] at hv
  filter_upwards [hp,hv.eventually (gt_mem_nhds (by positivity : 0 < s^2/2))] with i hi hu
  have ht' : 0 < T i := hi
  have hb : (s/T i)^2/2 ≤ exp (s/T i) := by
    have hn : 0 ≤ s/T i := by positivity
    linarith [Real.quadratic_le_exp_of_nonneg hn]
  have hh := mul_le_mul_of_nonneg_right hb (sq_nonneg (T i))
  rw [show (s/T i)^2/2*(T i)^2 = s^2/2 by field_simp; ring] at hh
  apply le_of_mul_le_mul_right _ ht'
  linarith only [hh,show C*T i < s^2/2 from hu]

theorem road_budget (ht : Tendsto T l (𝓝[>] 0)) (hs : 0 < s) (R C : ℝ) (hc : 0 ≤ C) :
    ∀ᶠ i in l, C * roadCost R (s/4) (T i) ≤ exp (s/T i)/4 := by
  let M := 1+exp (2*π*R)*(coarseFee R)^2
  have hm : 0 < M := by unfold M; positivity
  obtain ⟨h,hp⟩ := tendsto_nhdsWithin_iff.mp ht
  filter_upwards [hp,h.eventually (gt_mem_nhds zero_lt_one),
    small_power ht (by positivity : 0 < s/4) (1+4*C*M)] with i hi hu hv
  let t := T i
  let E := exp (s/4/t)
  have ht' : 0 < t := hi
  have hu' : t < 1 := hu
  have hE : 0 < E := exp_pos _
  have hn : 4*C*M ≤ (E*t)^2 := by
    have hb : 0 ≤ 4*C*M := by positivity
    have hh : 1+4*C*M ≤ E*t := hv
    nlinarith [sq_nonneg (E*t-1)]
  have h₁ : (1+roadFee R t)*t^2 ≤ M := by
    unfold M roadFee
    rw [add_mul,one_mul,mul_assoc,div_pow,div_mul_cancel₀ _ (pow_ne_zero 2 ht'.ne')]
    exact add_le_add (pow_le_one₀ ht'.le hu'.le) le_rfl
  have h₂ : exp (s/t) = E^4 := by
    unfold E
    rw [show s/t = s/4/t+s/4/t+(s/4/t+s/4/t) by ring,exp_add,exp_add]
    ring
  change C * (E*(1+roadFee R t)*E) ≤ exp (s/t)/4
  rw [h₂]
  apply le_of_mul_le_mul_right _ (pow_pos ht' 2)
  linarith only [mul_le_mul_of_nonneg_left hn (sq_nonneg E),
    mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 4*C*E^2 by positivity)]

end Trial
end Lift
end Vision
end BridgeSpectrum
