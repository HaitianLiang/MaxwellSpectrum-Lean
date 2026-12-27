import LegRepresentation
import LegBounds

/-! Push a positive mixture on winding numbers and paths to its scalar radial precision. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
open Pair.Rotating

namespace Sew
open scoped ENNReal

open Radial
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  (B : PinnedGaussian μ) [IsProbabilityMeasure μ] {K : Kernel Pose}

def matAt (T a x : ℝ) (z : ℤ × Ω) :=
  matrix (T/2) a (winding (x-a) z.1) (B.path z.2)

def weightAt (T a x : ℝ) (z : ℤ × Ω) :=
  kernel1 T (winding (x-a) z.1) * ENNReal.ofReal (1/(π*T*√(matAt B T a x z).det))

def coeff (T a x : ℝ) (q : Point) (z : ℤ × Ω) :=
  quadratic (dual (matAt B T a x z)) q.1 q.2 / T

def tiltMeasure (T a x : ℝ) :=
  ((Measure.count : Measure ℤ).prod μ).withDensity (weightAt B T a x)

omit [IsProbabilityMeasure μ] in
theorem mat_meas (T a x : ℝ) : MeasSym (matAt B T a x) :=
  matrix_measurable B _ a ((show Measurable (winding (x-a)) from .of_discrete).comp
    measurable_fst) measurable_snd

omit [IsProbabilityMeasure μ] in
theorem coeff_meas (T a x : ℝ) (q : Point) : Measurable (coeff B T a x q) :=
  ((mat_meas B T a x).dualM.form (measurable_const (a := q))).div_const T

omit [IsProbabilityMeasure μ] in
theorem weightAt_meas (T a x : ℝ) : Measurable (weightAt B T a x) :=
  ((kernel1_measurable T).comp
    ((show Measurable (winding (x-a)) from .of_discrete).comp measurable_fst)).mul
    (measurable_const.div (measurable_const.mul (mat_meas B T a x).det.sqrt)).ennreal_ofReal

theorem tilt_series (T a x : ℝ) (q : Point) :
    (∫⁻ z, ENNReal.ofReal (exp (-coeff B T a x q z)) ∂tiltMeasure B T a x)
      = series B T a x q := by
  have hm : Measurable (fun z => ENNReal.ofReal (exp (-coeff B T a x q z))) :=
    (Real.measurable_exp.comp (coeff_meas B T a x q).neg).ennreal_ofReal
  have hh := weightAt_meas B T a x
  rw [tiltMeasure,lintegral_withDensity_eq_lintegral_mul _ hh hm]
  simp only [Pi.mul_apply]
  rw [lintegral_prod _ (hh.mul hm).aemeasurable,lintegral_count,series]
  apply tsum_congr
  intro n
  rw [single,averaged,← lintegral_const_mul' _ _ (show kernel1 T (winding (x-a) n) ≠ ⊤
    from ENNReal.ofReal_ne_top)]
  apply lintegral_congr
  intro ω
  simp only [Pi.mul_apply,weightAt,coeff,matAt,plane,spatial,neg_div,mul_assoc]

theorem finite_tilt (R : Represents K B) {T : ℝ} (ht : 0 < T) (ht' : T ≤ 2)
    (a x : ℝ) : IsFiniteMeasure (tiltMeasure B T a x) := by
  have h := tilt_series B T a x (0,0)
  rw [← R T ht ht'] at h
  simp only [coeff,quadratic,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    mul_zero,zero_mul,add_zero,zero_div,neg_zero,exp_zero,ENNReal.ofReal_one,
    lintegral_const,one_mul] at h
  exact ⟨lt_top_iff_ne_top.mpr (h.symm ▸ K.finite (T/2) (half_pos ht) (target a) (pose (0,0) x))⟩


omit [IsProbabilityMeasure μ] in
theorem coeff_bound {T : ℝ} (ht : 0 < T) (a : ℝ) (v : Pose) :
    ∀ᵐ z ∂tiltMeasure B T a v.2.2, (size v-1)/T ≤ coeff B T a v.2.2 (v.1,v.2.1) z := by
  have hg : ∀ᵐ ω ∂μ, ∀ n : ℤ, good (matrix (T/2) a (winding (v.2.2-a) n) (B.path ω)) :=
    ae_all_iff.mpr fun n => matrix_good B (half_pos ht) _ _
  apply Eventually.filter_mono (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hg] with z hz
  have h := dual_lower (hz z.1)
    (unit_trace (leg_continuous B _ _ _ _)) v.1 v.2.1
  rw [size,add_sub_cancel_left]
  exact div_le_div_of_nonneg_right h ht.le

theorem leg_mixture (R : Represents K B) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (a : ℝ) : Mixture t (leg K t a) := by
  intro v
  have hpos : 0 < 2*t := by positivity
  have hle : 2*t ≤ 2 := by linarith
  let c := coeff B (2*t) a v.2.2 (v.1,v.2.1)
  let W := tiltMeasure B (2*t) a v.2.2
  have hc : Measurable c := coeff_meas B _ _ _ _
  haveI : IsFiniteMeasure W := finite_tilt B R hpos hle a v.2.2
  refine ⟨W.map c,inferInstance,?_,?_⟩
  · apply (ae_map_iff hc.aemeasurable (p := fun r => (size v-1)/(2*t) ≤ r)
      (measurableSet_le measurable_const measurable_id)).mpr
    exact coeff_bound B hpos a v
  intro r _
  have hm : Measurable (fun c : ℝ => exp (-c*r^2)) := by fun_prop
  have hn : 0 ≤ᶠ[ae (W.map c)] (fun z => exp (-z*r^2)) :=
    Eventually.of_forall fun _ => (exp_pos _).le
  have hk := R (2*t) hpos hle a v.2.2 (r*v.1,r*v.2.1)
  rw [show 2*t/2=t by ring] at hk
  change (K.p t (target a) (pose (r*v.1,r*v.2.1) v.2.2)).toReal = _
  rw [hk,← tilt_series,integral_eq_lintegral_of_nonneg_ae hn hm.aestronglyMeasurable,
    lintegral_map hm.ennreal_ofReal hc]
  congr 1
  apply lintegral_congr
  intro z
  have he : -coeff B (2*t) a v.2.2 (r*v.1,r*v.2.1) z = -c z*r^2 := by
    simp only [c,coeff,quadratic]; ring
  rw [he]

end Sew

end Lift
end Vision
end BridgeSpectrum

