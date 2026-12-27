import WindFit

/-! Wrong-label and exterior contributions of a single cloud. Their exponential loss uses the prescribed radius, independent of the observable. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


def windLeak (T r : ℝ) := ENNReal.ofReal (exp (-(r^2)/T))

def windError (r : ℝ) (g : Torus n → ℝ) (a : Coord n) (y : Torus n) :=
  ENNReal.ofReal ((g y - windFit r a y)^2)

theorem windError_meas (hn : 3 ≤ n) (r : ℝ) {g : Torus n → ℝ} (hg : WindSmooth g) (a : Coord n) :
    Measurable (windError r g a) :=
  (((windSmooth_meas hn hg).sub (windFit_meas hn _ _)).pow_const (2:ℕ)).ennreal_ofReal

theorem wind_triangle (a b c : ℝ) :
    ENNReal.ofReal ((a-c)^2) ≤ 2 * ENNReal.ofReal ((a-b)^2) + 2 * ENNReal.ofReal ((b-c)^2) := by
  rw [← ENNReal.ofReal_ofNat (n := 2),← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (a-2*b+c)])

theorem wind_mismatch {T r : ℝ} (ht : 0 < T) (hr : 0 < r) (hs : r ≤ 1/4)
    (i : Fin n) (a : Coord n) {x : Coord n} (hx : ∑ k, x k = 0) :
    radial (T/2) x * ENNReal.ofReal ((a i - windFit r a (project (x+halfRay i)))^2) ≤
      windLeak T r * (4 * ENNReal.ofReal (lengthSq a)) := by
  let z : State n := ⟨(project (x+halfRay i),0),by
    change ∑ k, (x+halfRay i) k = 0
    simp [sum_add_distrib,hx,half_sum]⟩
  by_cases h : lengthSq x < r^2
  · have hw : z ∈ well r i := (well_iff _ _ _).mpr
      ⟨x+halfRay i,small_length_ball hr (by rwa [add_sub_cancel_right]),rfl⟩
    change radial _ _ * ENNReal.ofReal ((a i - windFit r a z.val.1)^2) ≤ _
    simp [windFit_at hs a hw]
  refine mul_le_mul' ?_ ?_
  · rw [radial,mul_div_cancel₀ T (by norm_num : (2:ℝ) ≠ 0)]
    exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr
      (div_le_div_of_nonneg_right (neg_le_neg (le_of_not_gt h)) ht.le))
  rw [← ENNReal.ofReal_ofNat (n := 4),← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  have hi : (a i)^2 ≤ lengthSq a :=
    single_le_sum (f := fun k => (a k)^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  change (a i - windFit r a z.val.1)^2 ≤ _
  nlinarith [windFit_range hs a z,sq_nonneg (a i + windFit r a z.val.1)]

theorem wind_cloud_local (hn : 3 ≤ n) {T r : ℝ} (ht : 0 < T) (hr : 0 < r) (hs : r ≤ 1/4)
    (i : Fin n) {g : Torus n → ℝ} (hg : WindSmooth g) (a : Coord n) :
    windCloud (T/2) i (windError r g a) ≤
      2 * windCloud (T/2) i (fun y => ENNReal.ofReal ((g y-a i)^2)) +
      2 * (windLeak T r * (4 * ENNReal.ofReal (lengthSq a))) := by
  let c := 2 * (windLeak T r * (4 * ENNReal.ofReal (lengthSq a)))
  let F (x : Coord n) := radial (T/2) x * ENNReal.ofReal ((g (project (x+halfRay i))-a i)^2)
  have hm : Measurable F := (radial_meas _).mul
    (((((windSmooth_meas hn hg).comp (project_meas.comp (measurable_id.add_const _))).sub_const
    _).pow_const (2:ℕ)).ennreal_ofReal)
  refine le_trans (b := ∫⁻ x, 2 * F x + c ∂angleLaw n (T/2)) (lintegral_mono_ae ?_) (le_of_eq ?_)
  · filter_upwards [angle_supported (T/2)] with x hx
    let y := project (x+halfRay i)
    refine (mul_le_mul_left' (wind_triangle (g y) (a i) (windFit r a y)) (radial _ x)).trans ?_
    rw [mul_add,mul_left_comm _ 2,mul_left_comm (radial _ _) 2]
    exact add_le_add le_rfl (mul_le_mul_left' (wind_mismatch ht hr hs i a hx) 2)
  rw [lintegral_add_left (measurable_const.mul hm),lintegral_const_mul _ hm,
    lintegral_const,measure_univ,mul_one]
  rfl

end Roots
end MaxwellNetwork
