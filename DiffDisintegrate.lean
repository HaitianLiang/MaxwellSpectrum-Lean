import DiffMixture

/-! The endpoint integral via the singular angular Gaussian and a Lebesgue density at fixed angular increment. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


def shifted (x : Cover n) (d : Coord n) (q : Space n) : Full n :=
  (project (x.1+d),x.2+q)

theorem shifted_joint (x : Cover n) : Measurable (Function.uncurry (shifted x)) :=
  (project_meas.comp (measurable_const.add measurable_fst)).prodMk
    (measurable_const.add measurable_snd)

theorem endpoint_identity (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t)
    (x : Cover n) (hx : ∑ i, x.1 i = 0) {f : Full n → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ b, f b.val ∂walk hn t ⟨quotientPoint x,hx⟩) =
      ∫⁻ d, ∫⁻ q, profile hn t x.1 d q * f (shifted x d q) ∂volume ∂angleLaw n t := by
  let H := fun w : Drivers n => ∫⁻ ξ, f (advance hn t x (w,ξ)) ∂batch n
  have ha : Measurable (advance hn t x) :=
    joint_apply (advance_joint hn t) measurable_const measurable_id
  have hm : Measurable H := (hf.comp ha).lintegral_prod_right'
  have he : (∫⁻ b, f b.val ∂walk hn t ⟨quotientPoint x,hx⟩) =
      ∫⁻ z, H (replaceEnd z) ∂(vectorLaw n).prod (batch n) := by
    rw [← lintegral_map hf measurable_subtype_coe,walk_project,lintegral_map hf ha,
      sourceLaw,lintegral_prod (fun z => f (advance hn t x z)) (hf.comp ha).aemeasurable,
      replace_preserves.lintegral_comp hm]
  have hg : Measurable (fun d => ∫⁻ q, profile hn t x.1 d q * f (shifted x d q)) :=
    ((profile_meas hn t x.1 measurable_fst measurable_snd).mul
      (hf.comp (shifted_joint x))).lintegral_prod_right'
  rw [he,lintegral_prod (fun z => H (replaceEnd z))
    (hm.comp replace_preserves.measurable).aemeasurable,angleLaw,lintegral_map hg (offset_meas t)]
  have h := cloud_law hn ht
  rw [show ae (batch n) = ae (((vectorLaw n).prod (batch n)).map replaceEnd)
    from congrArg ae replace_preserves.map_eq.symm] at h
  have hs := ae_of_ae_map replace_preserves.measurable.aemeasurable h
  apply lintegral_congr_ae
  filter_upwards [Measure.ae_ae_of_ae_prod hs] with e he'
  have hg' : Measurable (fun q => f (shifted x (offset t e) q)) :=
    hf.comp (joint_apply (shifted_joint x) measurable_const measurable_id)
  rw [← mixture hn ht x.1 (offset t e) hg']
  apply lintegral_congr_ae
  filter_upwards [he'] with w hw
  have hj : jump t (replaceEnd (e,w)) = offset t e := jump_pack t e (forgetEnd w)
  have hc : Measurable (fun ξ => cloud hn t x.1 (replaceEnd (e,w),ξ)) :=
    joint_apply (cloud_meas hn t) measurable_const (measurable_const.prodMk measurable_id)
  rw [← cloud_replaced hn,← hw,lintegral_map hg' hc]
  apply lintegral_congr
  intro ξ
  simp only [advance,shifted,hj]

end Roots
end MaxwellNetwork
