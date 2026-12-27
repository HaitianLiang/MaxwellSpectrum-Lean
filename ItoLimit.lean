import ItoSquare

/-! The independent-noise stochastic integral as an L² limit of left sums. -/
noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal
namespace BridgeSpectrum
namespace Vision
namespace Lift
namespace Sew
namespace SpatialIto

theorem clock_ae : ∀ᵐ s ∂clockLaw, s ∈ Ioc (0:ℝ) 1 := by
  have h : ∀ᵐ s : ℝ, s ≠ 0 := ae_iff.mpr (by simp)
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (s := unitTime) measurableSet_Icc,
    ae_restrict_of_ae h] with s hs hn
  exact ⟨lt_of_le_of_ne hs.1 (Ne.symm hn),hs.2⟩

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  (A : Wiener μ) (H : Input Ω)

omit [IsProbabilityMeasure μ] in
theorem det_limit : ∀ᵐ z ∂μ.prod clockLaw,
    Tendsto (fun n => det H n z) atTop (𝓝 (H.F z.1 z.2)) := by
  have h : ∀ᵐ z ∂μ.prod clockLaw, z.2 ∈ Ioc (0:ℝ) 1 :=
    (Measure.ae_prod_iff_ae_ae (measurable_snd measurableSet_Ioc)).mpr
      (Eventually.of_forall fun _ => clock_ae)
  exact h.mono fun z hz => coeff_limit (H.cont z.1) hz

theorem det_error (n m : ℕ) (z : Ω × ℝ) : ‖(det H n z - det H m z)^2‖ ≤ (2*H.C)^2 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  apply sq_le_sq.mpr
  apply le_trans (abs_sub _ _)
  have h (k : ℕ) : |det H k z| ≤ H.C := coeff_bound (H.bound _) k _
  exact (add_le_add (h n) (h m)).trans (by rw [two_mul]; exact le_abs_self _)

theorem mesh_cauchy : CauchySeq (mesh A H) := by
  let R := fun (k : ℕ × ℕ) (z : Ω × ℝ) => (det H k.1 z - det H k.2 z)^2
  have he : Tendsto (fun k => ∫ z, R k z ∂μ.prod clockLaw) atTop (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence
      (μ := μ.prod clockLaw) (F := R) (l := atTop) (f := fun _ => (0:ℝ))
      (fun _ => (2*H.C)^2)
      (Eventually.of_forall fun k =>
        (((det_meas H k.1).sub (det_meas H k.2)).pow_const 2).aestronglyMeasurable)
      (Eventually.of_forall fun k => Eventually.of_forall (det_error H k.1 k.2))
      (integrable_const _) (by
        filter_upwards [det_limit (μ := μ) H] with z hz
        rw [← prod_atTop_atTop_eq]
        simpa [R,Function.comp_def] using
          ((hz.comp (tendsto_fst (g := (atTop : Filter ℕ)))).sub
            (hz.comp (tendsto_snd (f := (atTop : Filter ℕ))))).pow 2)
    simpa using h
  rw [cauchySeq_iff_tendsto_dist_atTop_0]
  have ht : Tendsto (fun k : ℕ × ℕ => dist (mesh A H k.1) (mesh A H k.2)^2)
      atTop (𝓝 0) := by simp only [mesh_error]; exact he
  simpa only [Real.sqrt_sq dist_nonneg,Real.sqrt_zero] using ht.sqrt

def integrated : Lp ℝ 2 (μ.prod μ) :=
  Classical.choose (cauchySeq_tendsto_of_complete (mesh_cauchy A H))

theorem ito_limit : Tendsto (mesh A H) atTop (𝓝 (integrated A H)) :=
  Classical.choose_spec (cauchySeq_tendsto_of_complete (mesh_cauchy A H))

def ito (p : Ω × Ω) := integrated A H p

theorem ito_meas : Measurable (ito A H) := (Lp.stronglyMeasurable _).measurable

theorem ito_square : MemLp (ito A H) 2 (μ.prod μ) := Lp.memLp _

theorem ito_isometry :
    (∫ z, (ito A H z)^2 ∂μ.prod μ) = ∫ z, (H.F z.1 z.2)^2 ∂μ.prod clockLaw := by
  have he (n : ℕ) : ‖mesh A H n‖^2 = ∫ z, (det H n z)^2 ∂μ.prod clockLaw := by
    rw [Pair.l2_square]
    have h : (∫ z, (mesh A H n z)^2 ∂μ.prod μ) = ∫ z, (approx A H n z)^2 ∂μ.prod μ :=
      integral_congr_ae ((mesh_eq A H n).mono fun z hz => congrArg (fun r => r^2) hz)
    rw [h,integral_prod _ (approx_mem A H n).integrable_sq,
      integral_prod _ (det_mem H n).integrable_sq]
    exact integral_congr_ae (Eventually.of_forall fun ω => (row_iso A (left_row n (H.F ω))).2)
  have ht := (ito_limit A H).norm.pow 2
  simp only [he,Pair.l2_square (integrated A H)] at ht
  exact tendsto_nhds_unique ht (tendsto_integral_of_dominated_convergence
    (fun _ => H.C ^ 2) (fun n => ((det_meas H n).pow_const 2).aestronglyMeasurable)
    (integrable_const _) (fun n => Eventually.of_forall (det_bound H n))
    ((det_limit H).mono fun z hz => hz.pow 2))

end SpatialIto
end Sew
end Lift
end Vision
end BridgeSpectrum
