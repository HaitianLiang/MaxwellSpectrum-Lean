import TwoLifts

/-! A nonnegative product integrand for pointwise lower bounds. The two spatial legs use independent pinned paths. -/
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

open Pair.Rotating
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (B : PinnedGaussian μ) (i : Bool)

def particle (j : Bool) (t r v : ℝ) (y : Point) (z : Ω × Ω) :=
  draw i j t r v * (longBell B i j t r v y z.1 * shortBell B i t r v y z.2)

def ensemble (t r v : ℝ) (y : Point) (z : Ω × Ω) :=
  particle B i true t r v y z + particle B i false t r v y z

variable {t : ℝ}

theorem particle_nn (ht : 0 < t) (j : Bool) (r v : ℝ) (y : Point) (z : Ω × Ω) :
    0 ≤ particle B i j t r v y z :=
  mul_nonneg (draw_pos _ _ ht _ _).le (mul_nonneg (bell_nn _ _ _) (bell_nn _ _ _))

theorem particle_identity (ht : 0 < t) (j : Bool) (r v : ℝ) (y : Point) (z : Ω × Ω) :
    ENNReal.ofReal (particle B i j t r v y z) =
    (ENNReal.ofReal (rawScale t) * (kernel1 t (longInc j t v) * kernel1 t (shortInc i t r v))) *
    (plane B t (longBase i t r) (longInc j t v) (place i t y) z.1 *
      plane B t (shortBase i t r) (shortInc i t r v) (place i t y) z.2) := by
  rw [particle,ENNReal.ofReal_mul (draw_pos _ _ ht _ _).le,
    ENNReal.ofReal_mul (show 0 ≤ longBell B i j t r v y z.1 from bell_nn _ _ _),
    long_exact B i j ht,short_exact B i ht,← draw_exact i j ht]
  ac_rfl

theorem particle_meas (ht : 0 < t) (j : Bool) (r v : ℝ) (y : Point) :
    Measurable (fun z => ENNReal.ofReal (particle B i j t r v y z)) := by
  simp_rw [particle_identity B i ht]
  exact measurable_const.mul
    ((plane_measurable B _ _ measurable_const measurable_const measurable_fst).mul
      (plane_measurable B _ _ measurable_const measurable_const measurable_snd))

theorem ensemble_meas (ht : 0 < t) (r v : ℝ) (y : Point) {c : ℝ} (hc : 0 ≤ c) :
    Measurable (fun z => ENNReal.ofReal (c*ensemble B i t r v y z)) := by
  simp_rw [ENNReal.ofReal_mul hc,ensemble,ENNReal.ofReal_add (particle_nn B i ht true r v y _)
    (particle_nn B i ht false r v y _)]
  exact measurable_const.mul ((particle_meas B i ht _ _ _ _).add (particle_meas B i ht _ _ _ _))

variable [IsProbabilityMeasure μ]

theorem particle_total (ht : 0 < t) (j : Bool) (r v : ℝ) (y : Point) :
    (∫⁻ z, ENNReal.ofReal (particle B i j t r v y z) ∂μ.prod μ) = ENNReal.ofReal (rawScale t) *
      (single B t (longBase i t r) (longInc j t v) (place i t y) *
       single B t (shortBase i t r) (shortInc i t r v) (place i t y)) := by
  have hm (a l : ℝ) : Measurable (plane B t a l (place i t y)) :=
    plane_measurable B t _ measurable_const measurable_const measurable_id
  simp_rw [particle_identity B i ht,kernel1]
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)),lintegral_prod_mul (hm _ _).aemeasurable (hm _ _).aemeasurable]
  unfold single averaged kernel1
  ac_rfl

theorem ensemble_lower {h : Twice B} (p : Parameters (explicitKernel B h))
    (y : Point) (v : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    (∫⁻ z, ENNReal.ofReal (c*ensemble B i p.T p.tilt v y z) ∂μ.prod μ) ≤
      ENNReal.ofReal (c*signalAt p i y v) := by
  simp_rw [ENNReal.ofReal_mul hc,ensemble,ENNReal.ofReal_add
    (particle_nn B i p.time true p.tilt v y _) (particle_nn B i p.time false p.tilt v y _)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_add_left (particle_meas B i p.time true _ _ _),particle_total B i p.time,
    particle_total B i p.time,signal_identity B i,← mul_add,← add_mul]
  exact mul_le_mul_left' (mul_le_mul_left' (mul_le_mul' (two_winds B i _ _ _ _)
    (one_wind B i _ _ _ _)) _) _

end Trial
end Lift
end Vision
end BridgeSpectrum
