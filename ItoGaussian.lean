import ItoLimit

/-! Simultaneous conditional Gaussian laws for two integrals against the same spatial noise. -/
noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal
namespace BridgeSpectrum
namespace Vision
namespace Lift
namespace Sew
namespace SpatialIto

theorem coeff_sq_limit {f : ℝ → ℝ} {C : ℝ} (hf : Continuous f) (hc : ∀ s, |f s| ≤ C) :
    Tendsto (fun n => ∫ s in unitTime, (coeff n f s)^2)
      atTop (𝓝 (∫ s in unitTime, (f s)^2)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => C^2) (fun n => ?_)
    (integrable_const _) (fun n => Eventually.of_forall fun s => ?_)
    (clock_ae.mono fun s hs => (coeff_limit hf hs).pow 2)
  · exact ((left_meas n (f := fun _ => f) (w := atom)
      (fun _ => measurable_const) atom_meas).pow_const 2).aestronglyMeasurable
  · rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact sq_le_sq.mpr ((coeff_bound hc _ _).trans (le_abs_self _))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  (A : Wiener μ) (H K : Input Ω)

theorem aeseq {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∀ᵐ z ∂μ.prod μ,
      Tendsto (fun n => approx A H (k (r n)) z) atTop (𝓝 (ito A H z)) := by
  obtain ⟨r,hr,he⟩ :=
    (tendstoInMeasure_of_tendsto_Lp ((ito_limit A H).comp hk)).exists_seq_tendsto_ae
  refine ⟨r,hr,?_⟩
  filter_upwards [he,ae_all_iff.mpr (mesh_eq A H)] with z hz hh
  exact hz.congr (fun n => hh (k (r n)))

theorem pair_ae :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧ ∀ᵐ ω ∂μ, ∀ᵐ ξ ∂μ,
      Tendsto (fun n => approx A H (k n) (ω,ξ)) atTop (𝓝 (ito A H (ω,ξ))) ∧
      Tendsto (fun n => approx A K (k n) (ω,ξ)) atTop (𝓝 (ito A K (ω,ξ))) := by
  obtain ⟨r,hr,he⟩ := aeseq A H (k := id) tendsto_id
  obtain ⟨s,hs,hg⟩ := aeseq A K hr.tendsto_atTop
  refine ⟨r ∘ s,hr.tendsto_atTop.comp hs.tendsto_atTop,?_⟩
  filter_upwards [Measure.ae_ae_of_ae_prod he,Measure.ae_ae_of_ae_prod hg] with ω hw hw'
  filter_upwards [hw,hw'] with ξ hx hx'
  exact ⟨hx.comp hs.tendsto_atTop,hx'⟩

theorem conditional_normal :
    ∀ᵐ ω ∂μ, ∀ u v : ℝ, ∃ b : ℝ≥0,
      (b:ℝ) = (∫ s in unitTime, (u*H.F ω s + v*K.F ω s)^2) ∧
      μ.map (fun ξ => u*ito A H (ω,ξ) + v*ito A K (ω,ξ)) = gaussianReal 0 b := by
  obtain ⟨k,hk,he⟩ := pair_ae A H K
  filter_upwards [he] with ω hw
  intro u v
  let f := fun s => u*H.F ω s + v*K.F ω s
  have hf : Continuous f :=
    (continuous_const.mul (H.cont ω)).add (continuous_const.mul (K.cont ω))
  have hb (s : ℝ) : |f s| ≤ |u| * H.C + |v| * K.C := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (H.bound ω s) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (K.bound ω s) (abs_nonneg _))
  refine WienerTree.gaussian_limit (f := fun n ξ => left (k n) f (A.W ξ))
    (a := fun n => ∫ s in unitTime, (coeff (k n) f s)^2)
    (fun n => left_meas (k n) (f := fun _ => f) (w := A.W) (fun _ => measurable_const)
      (fun s => A.joint.comp (measurable_id.prodMk measurable_const)))
    ((measurable_const.mul ((ito_meas A H).comp (measurable_const.prodMk measurable_id))).add
     (measurable_const.mul ((ito_meas A K).comp (measurable_const.prodMk measurable_id))))
    ?_ (fun n => row_gauss A (left_row (k n) f)) ((coeff_sq_limit hf hb).comp hk)
  filter_upwards [hw] with ξ hξ
  simp only [f,left_linear]
  exact (hξ.1.const_mul u).add (hξ.2.const_mul v)

end SpatialIto
end Sew
end Lift
end Vision
end BridgeSpectrum
