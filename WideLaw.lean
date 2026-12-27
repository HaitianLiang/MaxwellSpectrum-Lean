import TimeGradient

/-! A probability majorant using the same bridge covariance and twice the conditional variance. -/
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

def widePlane (t a l : ℝ) (q : Point) (ω : Ω) :=
  spatial (4*t) (matrix t a l (B.path ω)) q.1 q.2
def wideTerm (t a l : ℝ) (q : Point) :=
  kernel1 (4*t) l * ∫⁻ ω, widePlane B t a l q ω ∂μ
def wide (t : ℝ) (z y : Pose) :=
  ∑' n : ℤ, wideTerm B t z.2.2 (inc z.2.2 n y) (y.1-z.1,y.2.1-z.2.1)

variable [IsProbabilityMeasure μ]

theorem wide_meas {X : Type*} [MeasurableSpace X] (t a : ℝ) {l : X → ℝ} {q : X → Point}
    (hl : Measurable l) (hq : Measurable q) :
    Measurable (fun x => wideTerm B t a (l x) (q x)) :=
  ((kernel1_measurable _).comp hl).mul
    ((matrix_measurable B t a (hl.comp measurable_fst) measurable_snd).spatialM _
      (hq.comp measurable_fst)).lintegral_prod_right'

theorem wide_slice {t : ℝ} (ht : 0 < t) (a l : ℝ) :
    (∫⁻ q, wideTerm B t a l q) = kernel1 (4*t) l := by
  have hm : Measurable (Function.uncurry (widePlane B t a l)) :=
    (matrix_measurable B _ a measurable_const measurable_snd).spatialM _ measurable_fst
  unfold wideTerm
  rw [lintegral_const_mul' _ _ (show kernel1 (4*t) l ≠ ⊤ from ENNReal.ofReal_ne_top),
    lintegral_lintegral_swap hm.aemeasurable]
  have he : (∫⁻ ω, ∫⁻ q, widePlane B t a l q ω ∂volume ∂μ) = 1 := by
    have h₀ : (∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂μ) = 1 := by simp
    refine Eq.trans ?_ h₀
    apply lintegral_congr_ae
    filter_upwards [matrix_good B ht a l] with ω hω
    exact spatial_unit hω (by positivity : 0 < 4*t)
  rw [he,mul_one]

theorem wide_unit {t : ℝ} (ht : 0 < t) (z : Pose) :
    (∫⁻ y, wide B t z y ∂base) = 1 := by
  have hh : Measurable (wide B t z) :=
    Measurable.ennreal_tsum fun n => wide_meas B t _ (show Measurable (inc z.2.2 n) by
      unfold inc winding; fun_prop)
      (show Measurable (fun y : Pose => (y.1-z.1,y.2.1-z.2.1)) by fun_prop)
  rw [change_chart hh]
  have hi (x : ℝ) : (∫⁻ q : Point, wide B t z (pose q x)) =
      ∑' n : ℤ, kernel1 (4*t) (x+n*π-z.2.2) := by
    let f := fun n => wideTerm B t z.2.2 (winding (x-z.2.2) n)
    have hm (n : ℤ) : Measurable (f n) := wide_meas B _ _ measurable_const measurable_id
    change (∫⁻ q : Point, ∑' n, f n (q-(z.1,z.2.1))) = _
    rw [lintegral_sub_right_eq_self (fun u => ∑' n, f n u),lintegral_tsum (fun n => (hm n).aemeasurable)]
    apply tsum_congr
    intro n
    unfold f
    rw [wide_slice B ht,winding,show x-z.2.2+n*π=x+n*π-z.2.2 by ring]
  simp_rw [hi]
  have hm (n : ℤ) : Measurable (fun x : ℝ => kernel1 (4*t) (x+n*π-z.2.2)) :=
    (kernel1_measurable _).comp (by fun_prop)
  rw [lintegral_tsum (fun n => (hm n).aemeasurable),
    unfold_period (fun x => kernel1 (4*t) (x-z.2.2)),angular_unit (by positivity)]

end Regularity
end Sew
end Lift
end Vision
end BridgeSpectrum
