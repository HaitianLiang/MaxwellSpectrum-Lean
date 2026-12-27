import FiniteEntropy
import ShiftSemigroup

/-! From the entropy identities to the relative horizontal derivative estimate, with explicit constants. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
open Pair.Rotating

namespace Sew
open scoped ENNReal

namespace Regularity
open Metric

open Radial
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (B : PinnedGaussian μ)
variable [IsProbabilityMeasure μ] {t d : ℝ} {z : Pose}
theorem mean_curvature (hB : BridgeLaw B) (ht' : t ≤ 1) (h : FlowLaw B t d z)
    (u : ℝ) (hu : u ∈ Ioo 0 (t/4)) :
    (t/4-u)*average B t d z extra u ≤
    2*(t/4-u)*average B t d z iter u+(t/4-u)^2*average B t d z iterExtra u+
      7*average B t d z gamma u := by
  have hh := h.int u hu
  have h₁ := hh iter (by simp)
  have h₂ := hh iterExtra (by simp)
  have h₃ := hh gamma (by simp)
  have h₄ := hh extra (by simp)
  let a := t/4-u
  have ha : 0 ≤ a := sub_nonneg.mpr hu.2.le
  unfold average
  rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,← integral_const_mul,
      ← integral_add (h₁.const_mul _) (h₂.const_mul _),
      ← integral_add (show Integrable (fun a => 2*(t/4-u)*integrand B t d u iter a +
        (t/4-u)^2*integrand B t d u iterExtra a) (flow B z u) from
          (h₁.const_mul (2*(t/4-u))).add (h₂.const_mul ((t/4-u)^2))) (h₃.const_mul _)]
  refine integral_mono (h₄.const_mul (t/4-u))
    (((h₁.const_mul (2*(t/4-u))).add (h₂.const_mul ((t/4-u)^2))).add (h₃.const_mul 7)) ?_
  intro y
  have hp : 0 < legAt B t d u y := positive_profile B hB (by linarith [hu.1,hu.2]) d y
  have hc := mul_le_mul_of_nonneg_left
    (curvature (logData (legAt B t d u) y) ha (by unfold a; linarith [hu.1])) hp.le
  unfold a at hc
  simp only [Pi.add_apply,integrand]
  linarith only [hc]

theorem flow_half (hB : BridgeLaw B) (ht : 0 < t) (d : ℝ) (z : Pose) :
    (∫ y, legAt B t d (t/4) y ∂flow B z (t/4)) = profile B t d z := by
  rw [flow,if_neg (by positivity : t/4 ≠ 0),legAt,show t-2*(t/4) = t/2 by ring,
    show 2*(t/4)=t/2 by ring]
  exact Offset.half_integral B hB (twice_of_bridge B hB) ht d z

theorem entropy_end (hB : BridgeLaw B) (ht : 0 < t) (ht' : t ≤ 1) (d : ℝ) (z : Pose) :
    entropy B t d z (t/4) ≤ profile B t d z * log (ceiling t) := by
  have hi : Integrable (legAt B t d (t/4)) (flow B z (t/4)) := by
    by_contra hn
    exact (positive_profile B hB ht d z).ne' ((flow_half B hB ht d z).symm.trans (integral_undef hn))
  rw [← flow_half B hB ht d z,← integral_mul_const]
  refine integral_mono (entropy_integrable B hB ht ht' d z) (hi.mul_const _) fun y => ?_
  have hp : 0 < legAt B t d (t/4) y := positive_profile B hB (by linarith) d y
  refine mul_le_mul_of_nonneg_left (log_le_log hp ?_) hp.le
  unfold legAt
  rw [show t-2*(t/4)=t/2 by ring]
  exact half_upper B hB ht ht' d y

theorem fisher (hB : BridgeLaw B) (ht : 0 < t) (ht' : t ≤ 1) (h : FlowLaw B t d z) :
    t*gamma (logData (profile B t d) z) ≤ 32 * (log (ceiling t) - log (profile B t d z)) := by
  have h₀ := interpolate (H := average B t d z iter) (J := average B t d z iterExtra)
    (by positivity : 0 < t/4) h.cF h.cP h.cQ fun u hu =>
      ⟨h.first u hu,h.second u hu,h.third u hu,mean_curvature B hB ht' h u hu⟩
  have he := entropy_end B hB ht ht' d z
  have hp := positive_profile B hB ht d z
  have e : entropy B t d z 0 = profile B t d z * log (profile B t d z) := by
    simp [entropy,flow,legAt]
  have e' (g) : average B t d z g 0 = profile B t d z * g (logData (profile B t d) z) := by
    simp [average,integrand,flow,legAt]
  rw [e,e',e'] at h₀
  have hn : 0 ≤ (t/4)^2/2*(profile B t d z*extra (logData (profile B t d) z)) := by
    unfold extra; positivity
  apply le_of_mul_le_mul_left _ hp
  linarith only [h₀,hn,he]

theorem component {k : Pose → ℝ} (hk : ContDiff ℝ 2 k) (hp : 0 < k z) (i : Fin 2) :
    (differentiate i k z)^2 ≤ (k z)^2 * gamma (logData k z) := by
  have he : fderiv ℝ (fun p => log (k p)) z = (k z)⁻¹ • fderiv ℝ k z :=
    ((Real.hasDerivAt_log hp.ne').comp_hasFDerivAt z (d₁ hk z).hasFDerivAt).fderiv
  unfold differentiate gamma logData
  simp only [he,ContinuousLinearMap.smul_apply,smul_eq_mul,mul_pow,mul_add,← mul_assoc,
    ← mul_pow,mul_inv_cancel₀ hp.ne',one_pow,one_mul]
  fin_cases i
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · exact le_add_of_nonneg_left (sq_nonneg _)

def Hscore := √(32*entropyCost)

theorem score_from_flow (hB : BridgeLaw B) (h : ∀ t, 0 < t → t ≤ 1 → ∀ d z, FlowLaw B t d z) :
    ScoreBound B Hscore := by
  intro t ht hu d z i
  have hp := positive_profile B hB ht d z
  have hc := component (twice_of_bridge B hB t ht d) hp i
  have hf := fisher B hB ht hu (h t ht hu d z)
  have hr := ratio B hB ht d z
  have h₁ : t^2 * gamma (logData (profile B t d) z) ≤ 32*entropyCost*size z := by
    linarith only [mul_le_mul_of_nonneg_left hf ht.le,hr]
  have h₂ := peak_pos
  have h₃ : 0 ≤ 32*entropyCost := by unfold entropyCost; positivity
  have hz := size_pos z
  have hq : 0 ≤ Hscore * √(size z) * profile B t d z := by unfold Hscore; positivity
  apply le_of_sq_le_sq _ hq
  rw [Hscore,mul_pow,mul_pow,mul_pow,sq_abs,sq_sqrt h₃,sq_sqrt hz.le]
  linarith only [mul_le_mul_of_nonneg_left hc (sq_nonneg t),
    mul_le_mul_of_nonneg_right h₁ (sq_nonneg (profile B t d z))]

end Regularity

end Sew

end Lift
end Vision
end BridgeSpectrum

