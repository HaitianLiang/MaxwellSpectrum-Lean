import DiffConservative

/-! Full support on the quotient of the zero-sum cover. In particular, the spatial cutoff is genuinely nonconstant. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


open Metric

theorem positive_tube (hn : 3 ≤ n) {T r : ℝ} (ht : 0 < T) (hr : 0 < r)
    (b : Cover n) (hb : ∑ i, b.1 i = 0) :
    0 < maxwellMeasure hn T (Subtype.val ⁻¹' tube b r) := by
  refine pos_iff_ne_zero.mpr fun hzero => ?_
  have hprior : prior hn T (Subtype.val ⁻¹' tube b r) = 0 :=
    (condition_equivalent (prior hn T) hn (half_pos ht)
      (quotientPoint (ray (originIndex hn),0)) _
      (measurable_subtype_coe (tube_meas hn b r))).mp hzero
  apply (show 0 < prior hn T (Subtype.val ⁻¹' tube b r) from ?_).ne' hprior
  let U := tube b r
  let g := U.indicator (fun _ => (1:ℝ≥0∞))
  have hu : MeasurableSet U := tube_meas hn _ _
  have hg : Measurable g := measurable_const.indicator hu
  have h := walk_likelihood hn (half_pos ht) (startPoint n) hg
  have he : (∫⁻ z, g z.val ∂prior hn T) = prior hn T (Subtype.val ⁻¹' U) := by
    have he' : (fun z : State n => g z.val) =
        (Subtype.val ⁻¹' U).indicator (fun _ => (1:ℝ≥0∞)) := by
      ext z
      by_cases hz : z.val ∈ U
      · rw [Set.indicator_of_mem (show z ∈ Subtype.val ⁻¹' U from hz)]
        exact Set.indicator_of_mem hz _
      rw [Set.indicator_of_not_mem (show z ∉ Subtype.val ⁻¹' U from hz)]
      exact Set.indicator_of_not_mem hz _
    rw [he',lintegral_indicator (measurable_subtype_coe hu)]
    simp
  have hm : Measurable (fun z => likelihood hn (T/2) (quotientPoint z) (startPoint n) *
      g (quotientPoint z)) :=
    (joint_apply (likelihood_joint hn _) quotient_meas measurable_const).mul (hg.comp quotient_meas)
  rw [← he]
  refine lt_of_lt_of_eq ?_ h.symm
  rw [lintegral_pos_iff_support hm]
  apply (reference_pos (half_pos ht) b hb hr).trans_le
  apply measure_mono
  intro z hz
  change quotientPoint z ∈ U at hz
  change likelihood hn (T/2) (quotientPoint z) (startPoint n) * g (quotientPoint z) ≠ 0
  rw [show g (quotientPoint z) = 1 from Set.indicator_of_mem hz _,mul_one]
  exact (density_pos hn (half_pos ht) _ _).ne'


theorem spatial_support (hn : 3 ≤ n) {T : ℝ} (ht : 0 < T)
    {f : Space n → ℝ} (hf : Continuous f) {c : ℝ}
    (he : ∀ᵐ x ∂maxwellMeasure hn T, f x.val.2 = c) (z : Space n) : f z = c := by
  by_contra hz
  have ho : IsOpen {q | f q ≠ c} := (isClosed_eq hf continuous_const).isOpen_compl
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp ho z hz
  refine (positive_tube hn ht hr (0,z) (by simp)).ne' ?_
  apply measure_mono_null _ (ae_iff.mp he)
  rintro x ⟨⟨w,q⟩,hq,hx⟩
  change (w,q) ∈ ball ((0:Coord n),z) r at hq
  rw [← ball_prod_same] at hq
  have h : q = x.val.2 := (Prod.mk.inj hx).2
  change f x.val.2 ≠ c
  rw [← h]
  exact hsub hq.2

theorem bump_nonconstant (hn : 3 ≤ n) {T : ℝ} (ht : 0 < T) (c : ℝ) :
    ¬ (∀ᵐ x ∂maxwellMeasure hn T, spatialBump n x.val.2 = c) := by
  intro h
  have hc := spatial_support hn ht (spatialBump n).continuous h
  have hc₁ := hc 0
  rw [(spatialBump n).eventuallyEq_one.self_of_nhds] at hc₁
  let z : Space n := fun _ => (2,0)
  have hz : (spatialBump n).rOut ≤ dist z 0 := by
    rw [dist_zero_right]
    apply le_trans _ (norm_le_pi_norm z (originIndex hn))
    change (2:ℝ) ≤ ‖((2,0) : Point)‖
    norm_num [Prod.norm_def]
  have hc₀ := hc z
  rw [(spatialBump n).zero_of_le_dist hz] at hc₀
  change (1:ℝ) = c at hc₁
  linarith

end Roots
end MaxwellNetwork
