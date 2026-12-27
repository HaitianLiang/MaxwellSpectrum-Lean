import WindSample

/-! An estimate on the original physical residual, valid for every full smooth test and every angular comparison function. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


def windDistance (hn : 3 ≤ n) (T : ℝ) (f : Full n → ℝ) (g : Torus n → ℝ) :=
  ∫⁻ z, ENNReal.ofReal ((f z.val - g z.val.1)^2) ∂maxwellMeasure hn T

def windPenalty (hn : 3 ≤ n) (T r : ℝ) (g : Torus n → ℝ) (i : Fin n) (x : Coord n) :=
  2 * windSelf hn T g i x + 2 * (windLeak T r * (4 * windSampleSq hn T g x))

def windPower (n : ℕ) (T : ℝ) := ENNReal.ofReal (T/2)^n

variable (hn : 3 ≤ n) {T r : ℝ} {g : Torus n → ℝ} {f : Full n → ℝ}

theorem wind_fit_compare (ht : 0 < T) (hr : 0 < r) (hs : r ≤ 1/4)
    (hf : testClass f) (hg : WindSmooth g) (a : Coord n) :
    windResidual hn T r f ≤ 2 * windDistance hn T f g +
      2 * windObservable hn T (windError r g a) := by
  have hm : Measurable (fun z : State n => ENNReal.ofReal ((f z.val - g z.val.1)^2)) :=
    ((((full_test_meas hn hf).comp measurable_subtype_coe).sub
    ((windSmooth_meas hn hg).comp measurable_subtype_coe.fst)).pow_const (2:ℕ)).ennreal_ofReal
  have hj : Measurable (fun z : State n => windError r g a z.val.1) :=
    (windError_meas hn r hg a).comp measurable_subtype_coe.fst
  rw [windDistance,windObservable,← lintegral_const_mul _ hm,← lintegral_const_mul _ hj,
    ← lintegral_add_left (measurable_const.mul hm)]
  exact (wind_projection hn ht hr hs hf a).trans
    (lintegral_mono fun x => wind_triangle (f x.val) (g x.val.1) (windFit r a x.val.1))

theorem wind_sample_compare (ht : 0 < T) (hu : T/2 ≤ 1) (hv : speed n (T/2) ≤ 1)
    (hr : 0 < r) (hs : r ≤ 1/4) (hf : testClass f) (hg : WindSmooth g) (x : Coord n) :
    windPower n T * windResidual hn T r f ≤ windPower n T * (2 * windDistance hn T f g) +
      2 * (windLoss n * ∑ i, windPenalty hn T r g i x) := by
  let a := windSample (T/2) g x
  refine (mul_le_mul_left' (wind_fit_compare hn ht hr hs hf hg a) (windPower n T)).trans ?_
  rw [mul_add,mul_left_comm (windPower n T) 2 (windObservable _ _ _)]
  refine add_le_add le_rfl (mul_le_mul_left' ((wind_dominates hn ht hu hv
    (windError_meas hn r hg a)).trans ?_) 2)
  rw [mul_assoc,mul_sum]
  refine mul_le_mul_left' (sum_le_sum fun i _ => ?_) _
  have h := mul_le_mul_left' (wind_cloud_local hn ht hr hs i hg a) (windScale hn T)
  have hm : Measurable (fun y => ENNReal.ofReal ((g y-a i)^2)) :=
    (((windSmooth_meas hn hg).sub_const (a i)).pow_const (2:ℕ)).ennreal_ofReal
  rw [mul_add,windCloud_eq (half_pos ht) i hm,mul_left_comm (windScale hn T) 2,
    mul_left_comm (windScale hn T) 2,mul_left_comm (windScale hn T) (windLeak T r),
    mul_left_comm (windScale hn T) 4] at h
  exact h

theorem windPenalty_meas (T r : ℝ) (hg : WindSmooth g) (i : Fin n) :
    Measurable (windPenalty hn T r g i) :=
  (measurable_const.mul (windSelf_meas hn T hg i)).add
    (measurable_const.mul (measurable_const.mul (measurable_const.mul (windSampleSq_meas hn T hg))))

theorem windPenalty_bound (ht : 0 < T) (hu : T/2 ≤ 1) (r : ℝ) (hg : WindSmooth g) (i : Fin n) :
    (∫⁻ x, windPenalty hn T r g i x ∂windBase n) ≤
      2 * (3 * (windMoment n * (2 * windEnergy hn T g))) +
      2 * (windLeak T r * (4 * (n * windNorm hn T g))) := by
  have h := windSampleSq_meas hn T hg
  unfold windPenalty
  rw [lintegral_add_left (measurable_const.mul (windSelf_meas hn T hg i)),
    lintegral_const_mul _ (windSelf_meas hn T hg i),
    lintegral_const_mul _ (measurable_const.mul (measurable_const.mul h)),
    lintegral_const_mul _ (measurable_const.mul h),lintegral_const_mul _ h]
  exact add_le_add (mul_le_mul_left' (windSelf_bound hn ht hu hg i) _)
    (mul_le_mul_left' (mul_le_mul_left' (mul_le_mul_left' (windSampleSq_bound hn ht hg) _) _) _)

end Roots
end MaxwellNetwork
