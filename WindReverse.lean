import WindSpatial

/-! Matching converse. The spatial oscillation is dominated at every small time by the exact projection residual. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Metric

theorem wind_optimal (hn : 3 ≤ n) {T r : ℝ} (ht : 0 < T) (hr : 0 < r)
    (hs : r ≤ 1/4) {f : Full n → ℝ} (hf : testClass f) :
    ∃ a : Coord n, windResidual hn T r f =
      ∫⁻ x, ENNReal.ofReal ((f x.val - windFit r a x.val.1)^2) ∂maxwellMeasure hn T := by
  haveI := maxwell_probability hn ht
  let μ := maxwellMeasure hn T
  let F (x : State n) := f x.val
  let a : Coord n := fun i => (∫ x in well r i, F x ∂μ) / μ.real (well r i)
  refine ⟨a,?_⟩
  let G (i : Fin n) := (well r i).indicator (fun x => 2*a i*F x - (a i)^2)
  have hm : MemLp F 2 μ := entry_mem hn ht hf none
  have hi : Integrable F μ := hm.integrable (by norm_num)
  have hg (i) : Integrable (G i) μ :=
    ((hi.const_mul _).sub (integrable_const _)).indicator (well_meas hn r i)
  have hsum : Integrable (fun x => ∑ i, G i x) μ :=
    integrable_finset_sum _ (fun i _ => hg i)
  have hd : Integrable (fun x => (f x.val-windFit r a x.val.1)^2) μ := by
    simp_rw [windFit_square hs]
    exact hm.integrable_sq.sub hsum
  rw [← ofReal_integral_eq_lintegral_ofReal hd (ae_of_all _ fun _ => sq_nonneg _)]
  unfold windResidual
  apply congrArg ENNReal.ofReal
  simp_rw [windFit_square hs]
  change secondMoment hn T f - _ = ∫ x, (F x)^2 - ∑ i, G i x ∂μ
  rw [integral_sub hm.integrable_sq hsum,integral_finset_sum _ (fun i _ => hg i),
    PiLp.norm_sq_eq_of_L2]
  refine congrArg (fun x => secondMoment hn T f - x) (Eq.symm (sum_congr rfl fun i _ => ?_))
  let m := μ.real (well r i)
  have hp : 0 < m := ENNReal.toReal_pos (well_mass_pos hn ht hr i).ne' (measure_ne_top _ _)
  unfold G
  rw [integral_indicator (well_meas hn r i),
    integral_sub (hi.restrict.const_mul _) (integrable_const _),integral_const_mul,
    setIntegral_const,smul_eq_mul,Real.norm_eq_abs,sq_abs]
  change 2*a i * (∫ x in well r i, F x ∂μ) - m*(a i)^2 = ((∫ x in well r i, F x ∂μ)/√m)^2
  rw [div_pow _ (√m),Real.sq_sqrt hp.le,show a i = (∫ x in well r i, F x ∂μ) / m from rfl]
  field_simp
  ring

def windReverseConst (n : ℕ) := 2 * windVolume n + 2 * windPatchConst n

theorem windReverse_fin (hn : 3 ≤ n) : windReverseConst n < ⊤ :=
  ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by norm_num) measure_ball_lt_top,
    ENNReal.mul_lt_top (by norm_num) (windPatchConst_finite hn)⟩

theorem wind_reverse (hn : 3 ≤ n) {T r : ℝ} (ht : 0 < T) (hu : T/2 ≤ 1)
    (hv : speed n (T/2) ≤ 1) (hr : 0 < r) (hs : r ≤ 1/4) {f : Full n → ℝ} (hf : testClass f) :
    windSpatial hn T f ≤ windReverseConst n * windResidual hn T r f := by
  obtain ⟨a,ha⟩ := wind_optimal hn ht hr hs hf
  let G (z : Full n) := ENNReal.ofReal ((f z - windFit r a z.1)^2)
  let M := windResidual hn T r f
  have hG : Measurable G := (((full_test_meas hn hf).sub
    ((windFit_meas hn _ _).comp measurable_fst)).pow_const (2:ℕ)).ennreal_ofReal
  have he : M = ∫⁻ z, G z.val ∂maxwellMeasure hn T := ha
  have hh (q : Space n) : windDistance hn T f (windSlice f q) ≤
      2 * M + 2 * windObservable hn T (fun y => G (y,q)) := by
    have hm : Measurable (fun z : State n => G z.val) := hG.comp measurable_subtype_coe
    have hj : Measurable (fun z : State n => G (z.val.1,q)) :=
      hG.comp (measurable_subtype_coe.fst.prodMk measurable_const)
    rw [he,windObservable,← lintegral_const_mul _ hm,← lintegral_const_mul _ hj,
      ← lintegral_add_left (measurable_const.mul hm)]
    refine lintegral_mono fun z => ?_
    have h := wind_triangle (f z.val) (windFit r a z.val.1) (f (z.val.1,q))
    rw [sub_sq_comm (windFit _ _ _) (f (_,q))] at h
    exact h
  have h := lintegral_mono (μ := volume.restrict (ball (0:Space n) (T/2))) hh
  rw [lintegral_add_left measurable_const,lintegral_const,Measure.restrict_apply_univ,
    lintegral_const_mul' _ _ (by norm_num)] at h
  refine h.trans ?_
  rw [windReverseConst,add_mul,mul_right_comm 2 M,mul_assoc 2 (windPatchConst _)]
  refine add_le_add (mul_le_mul_right' (mul_le_mul_left'
    (measure_mono (ball_subset_ball hu)) _) _) (mul_le_mul_left' ?_ 2)
  rw [ha]
  exact wind_patch hn ht hu hv hG

end Roots
end MaxwellNetwork
