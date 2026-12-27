import ArcDet

/-! Synchronous control of the numerator of the action. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


theorem arc_adj {φ ψ χ p : ℝ → ℝ} (hf : Continuous φ) (hg : Continuous ψ)
    (hh : Continuous χ) (hp : Continuous p) (h : ArcChange φ ψ χ p)
    (hm : good (covariance φ)) (hn' : good (covariance ψ)) (ho : good (covariance χ))
    {t : ℝ} (ht : 0 < t) (q : Point) :
    ArcPair ((covariance φ).det*pulseAction t (covariance φ) q)
      ((covariance ψ).det*pulseAction t (covariance ψ) q)
      ((covariance χ).det*pulseAction t (covariance χ) q)
      (arcEnergy p*pulseAction t (covariance φ) q) := by
  have he {f : ℝ → ℝ} (hc : Continuous f) (hM : good (covariance f)) :
      (2*t)⁻¹ * (∫ u in unitTime, sample f (-q.2) q.1 u) =
      (covariance f).det * pulseAction t (covariance f) q := by
    rw [← integrate_quad hc]
    have hx := hM.2.2
    unfold pulseAction quadratic dual
    dsimp
    field_simp; ring
  have hi (f : ℝ → ℝ) (hc : Continuous f) : IntegrableOn (sample f (-q.2) q.1) unitTime :=
    (show Continuous (sample f (-q.2) q.1) by unfold sample; fun_prop).integrableOn_Icc
  have ha : IntegrableOn (fun u => 4*((-q.2)^2+q.1^2)*p u^2) unitTime :=
    ((hp.pow 2).integrableOn_Icc).const_mul _
  have ha' := arc_pair_integral (hi _ hf) (hi _ hg) (hi _ hh) ha
    (Eventually.of_forall fun u => ⟨sq_nonneg _,sq_nonneg _,sq_nonneg _,by positivity⟩) (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      unfold sample
      rw [(h _ hu).1,(h _ hu).2]
      exact arc_trig ..)
  have hv := ha'.mul (show 0 ≤ (2*t)⁻¹ by positivity)
  rw [he hf hm,he hg hn',he hh ho,integral_const_mul] at hv
  refine hv.mono (mul_nonneg hm.2.2.le (pulseAction_nn ht hm (unit_trace hf) q))
    (mul_nonneg hn'.2.2.le (pulseAction_nn ht hn' (unit_trace hg) q))
    (mul_nonneg ho.2.2.le (pulseAction_nn ht ho (unit_trace hh) q)) ?_
  rw [neg_sq,pulseAction,arcEnergy,← mul_div_assoc,inv_mul_eq_div,div_le_div_iff_of_pos_right (by positivity)]
  have hb : 0 ≤ ∫ u in unitTime, p u ^ 2 := integral_nonneg fun _ => sq_nonneg _
  linarith only [mul_le_mul_of_nonneg_right (dual_lower hm (unit_trace hf) q.1 q.2) hb,
    mul_nonneg hb (sq_nonneg q.1),mul_nonneg hb (sq_nonneg q.2)]

end Roots
end MaxwellNetwork
