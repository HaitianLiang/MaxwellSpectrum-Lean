import AngularJets

/-! Joint domination in the winding variable and Brownian bridge measure. Kernel equality and two derivative formulae. -/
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

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (B : PinnedGaussian μ)

def major (t a : ℝ) (x : Pose) (m : ℕ) (p : ℤ × Ω) :=
  tail m p.1 * patchWeight B t a (inc a p.1 x) m p.2

def terms (t a : ℝ) (p : ℤ × Ω) (z : Pose) := density t a (B.path p.2) p.1 z

theorem major_meas (t a : ℝ) (x : Pose) (m : ℕ) : Measurable (major B t a x m) := by
  have hm : Measurable (fun p : ℤ × Ω => patchWeight B t a (inc a p.1 x) m p.2) := by
    have hh : Measurable (fun p : Ω × ℤ => patchWeight B t a (inc a p.2 x) m p.1) :=
      measurable_from_prod_countable fun n => weight_meas B t a (inc a n x) m
    simpa only [Function.comp_def, Prod.fst_swap, Prod.snd_swap] using
      hh.comp (measurable_swap : Measurable (Prod.swap : ℤ × Ω → Ω × ℤ))
  unfold major
  exact ((show Measurable (tail m) from .of_discrete).comp measurable_fst).mul hm

theorem terms_meas (t a : ℝ) (z : Pose) : Measurable (fun p => terms B t a p z) := by
  have h : MeasSym (fun p : ℤ × Ω => cov t a (B.path p.2) p.1 z) :=
    matrix_measurable B t a ((show Measurable (fun n => inc a n z) from .of_discrete).comp
      measurable_fst) measurable_snd
  have hg : Measurable (fun p : ℤ × Ω => gauss t a p.1 z) :=
    (show Measurable (fun n => gauss t a n z) from .of_discrete).comp measurable_fst
  exact ((measurable_const.mul (measurable_const.div (measurable_const.mul h.det.sqrt))).mul
    (Real.measurable_exp.comp ((h.dualM.form (measurable_const (a := (z.1,z.2.1)))).neg.div_const _))).mul hg

variable [IsProbabilityMeasure μ]
theorem major_int (hB : BridgeLaw B) {t : ℝ} (ht : 0 < t) (a : ℝ) (x : Pose) (m : ℕ) :
    Integrable (major B t a x m) ((Measure.count : Measure ℤ).prod μ) := by
  refine (integrable_prod_iff (major_meas B t a x m).aestronglyMeasurable).mpr ⟨?_,?_⟩
  · exact Eventually.of_forall fun n => (weight_spec B hB ht a (inc a n x) m).1.const_mul (tail m n)
  · apply integrable_count_iff.mpr
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) ?_
      ((tail_sum m).mul_right (patchBound t m))
    intro n
    have hn : ∀ ω, 0 ≤ major B t a x m (n,ω) :=
      fun ω => mul_nonneg (tail_nn m n) (weight_nn B _ _ _ _ _)
    simp only [Real.norm_of_nonneg (hn _),Real.norm_of_nonneg (integral_nonneg hn)]
    dsimp only [major]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (weight_spec B hB ht a (inc a n x) m).2.1 (tail_nn m n)

theorem local_control (hB : BridgeLaw B) {t : ℝ} (ht : 0 < t) (a : ℝ) :
    LocalControl (terms B t a) ((Measure.count : Measure ℤ).prod μ) := by
  intro x
  obtain ⟨C,hC,m,hJ⟩ := density_poly ht a
  let D := C*(2+‖x‖)^m*angleCost t a x
  have hd : 0 ≤ D := by unfold D angleCost; positivity
  refine ⟨fun p => D*major B t a x m p,(major_int B hB ht a x m).const_mul D,?_⟩
  have ha := ae_all_iff.mpr (fun n => (weight_spec B hB ht a (inc a n x) m).2.2)
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ha.and (all_good B ht a))] with p hp z hz
  have hv : Valid t a (B.path p.2) := ⟨B.cont _,hp.2⟩
  refine (hJ _ hv p.1 z).mono ((radius_near hv hz ht hC p.1 m).trans ?_)
  unfold major
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left (hp.1 p.1 _ (inc_near hz a p.1)) (mul_nonneg hd (tail_nn _ _))

theorem profile_integral {t : ℝ} (ht : 0 < t) (a : ℝ) :
    profile B t a = fun z => ∫ p, terms B t a p z ∂(Measure.count.prod μ) := by
  ext z
  have hm := terms_meas B t a z
  have hn : ∀ p, 0 ≤ terms B t a p z := by intro p; unfold terms density gauss; positivity
  rw [profile,integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hn) hm.aestronglyMeasurable,
    lintegral_prod _ hm.ennreal_ofReal.aemeasurable,lintegral_count,series]
  congr 1
  apply tsum_congr
  intro n
  rw [single,averaged,← lintegral_const_mul' _ _ (show kernel1 (2*t) (winding (z.2.2-a) n) ≠ ⊤
    from ENNReal.ofReal_ne_top)]
  apply lintegral_congr
  intro ω
  simp only [kernel1,plane,spatial,terms,density,cov,inc,gauss,mul_div_cancel_left₀ t
    (by norm_num : (2:ℝ) ≠ 0)]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

theorem profile_derivatives (hB : BridgeLaw B) {t : ℝ} (ht : 0 < t) (a : ℝ) :
    ContDiff ℝ 2 (profile B t a) ∧
    (∀ x, fderiv ℝ (profile B t a) x =
      ∫ p, fderiv ℝ (terms B t a p) x ∂(Measure.count.prod μ)) ∧
    (∀ x, fderiv ℝ (fderiv ℝ (profile B t a)) x =
      ∫ p, fderiv ℝ (fderiv ℝ (terms B t a p)) x ∂(Measure.count.prod μ)) := by
  rw [profile_integral B ht a]
  exact integral_two (fun z => (terms_meas B t a z).aestronglyMeasurable) (local_control B hB ht a)

theorem twice_of_bridge (hB : BridgeLaw B) : Twice B :=
  fun _ ht a => (profile_derivatives B hB ht a).1

theorem twice_wiener (A : Wiener μ) : Twice (pinned A) :=
  twice_of_bridge _ (pinned_law A)

end Regularity

end Sew

end Lift
end Vision
end BridgeSpectrum

