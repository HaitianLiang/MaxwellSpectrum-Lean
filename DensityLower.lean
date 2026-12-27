import AngleBand

/-! Uniform lower envelope on the whole visual bundle, using a single suitably chosen lift. -/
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

open Radial
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (B : PinnedGaussian μ)

theorem band_choice (d : ℝ) : ∃ n : ℤ, π ≤ winding d n ∧ winding d n ≤ 2*π := by
  refine ⟨1-⌊d/π⌋,?_⟩
  have h := (le_div_iff₀ pi_pos).mp (Int.floor_le (d/π))
  have j := (div_lt_iff₀ pi_pos).mp (Int.lt_floor_add_one (d/π))
  unfold winding
  push_cast
  constructor <;> linarith

theorem dual_upper {φ : ℝ → ℝ} (hc : Continuous φ) (hd : 1/2048 < (covariance φ).det)
    (x y : ℝ) : quadratic (dual (covariance φ)) x y ≤ 2048*(x^2+y^2) := by
  let M := covariance φ
  have ht : M.a + M.d = 1 := unit_trace hc
  have hu : 0 ≤ quadratic M x y := by
    unfold M
    rw [integrate_quad hc]
    exact integral_nonneg fun _ => sq_nonneg _
  have h : 0 < M.det := by change 1/2048 < M.det at hd; linarith
  have e : quadratic (dual M) x y * M.det = x^2+y^2 - quadratic M x y := by
    simp only [quadratic,dual]
    field_simp
    linear_combination (x^2 + y^2)*ht
  change 1/2048 < M.det at hd
  apply le_of_mul_le_mul_right _ h
  rw [e]
  linarith [mul_le_mul_of_nonneg_left hd.le (by positivity : 0 ≤ x^2+y^2)]

def baseFactor (t : ℝ) := (√(π*(2*t)))⁻¹ * (1/(π*(2*t)))
def exponent (z : Pose) := (2*π)^2 + 2048*(z.1^2+z.2.1^2)
def bottom (t : ℝ) (z : Pose) := baseFactor t * exp (-exponent z/(2*t))

theorem bottom_pos {t : ℝ} (ht : 0 < t) (z : Pose) : 0 < bottom t z := by
  unfold bottom baseFactor; positivity

theorem bottom_le {t l : ℝ} (ht : 0 < t) (hl : π ≤ l) (hr : l ≤ 2*π)
    (a : ℝ) (z : Pose) (ω : Ω) (hm : good (matrix t a l (B.path ω)))
    (hd : 1/2048 < (matrix t a l (B.path ω)).det) :
    ENNReal.ofReal (bottom t z) ≤ kernel1 (2*t) l * plane B (2*t) a l (z.1,z.2.1) ω := by
  let M := matrix t a l (B.path ω)
  have hc := leg_continuous B t a l ω
  have hp : 0 < M.det := hm.2.2
  have he : √M.det ≤ 1 := by simpa using sqrt_le_sqrt (det_le hm (unit_trace hc))
  have hb := dual_upper hc hd z.1 z.2.1
  have hq : l^2 + quadratic (dual M) z.1 z.2.1 ≤ exponent z := by
    exact add_le_add (pow_le_pow_left₀ (pi_pos.le.trans hl) hr _) hb
  have h₁ : 1/(π*(2*t)) ≤ 1/(π*(2*t)*√M.det) :=
    one_div_le_one_div_of_le (by positivity) (mul_le_of_le_one_right (by positivity) he)
  have h₂ : exp (-exponent z/(2*t)) ≤ exp (-(l^2)/(2*t)) *
      exp (-quadratic (dual M) z.1 z.2.1 / (2*t)) := by
    rw [← exp_add,exp_le_exp,← add_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  unfold plane spatial kernel1
  rw [mul_div_cancel_left₀ t (by norm_num : (2:ℝ) ≠ 0), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  unfold bottom baseFactor
  refine (mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (√(π*(2*t)))⁻¹))
    h₂ (exp_pos _).le (by positivity)).trans ?_
  exact le_of_eq (by unfold M; ring)

variable [IsProbabilityMeasure μ]
theorem lower_envelope (hB : BridgeLaw B) {t : ℝ} (ht : 0 < t) (a : ℝ) (z : Pose) :
    bottom t z / 1024 ≤ profile B t a z := by
  obtain ⟨n,hl,hr⟩ := band_choice (z.2.2-a)
  let l := winding (z.2.2-a) n
  let D := (smallDet B t a l (1/2048))ᶜ
  have hm : MeasurableSet D := (small_meas B _ _ _ _).compl
  have hp : 1/1024 ≤ μ.real D := band_probability B hB ht a hl hr
  have hi : ENNReal.ofReal (bottom t z/1024) ≤ single B (2*t) a l (z.1,z.2.1) := by
    rw [single,averaged,← lintegral_const_mul' _ _ (show kernel1 (2*t) l ≠ ⊤
      from ENNReal.ofReal_ne_top)]
    calc
      _ ≤ ENNReal.ofReal (bottom t z) * μ D := by
        have hh := mul_le_mul_of_nonneg_left hp (bottom_pos ht z).le
        rw [← ENNReal.ofReal_toReal (measure_ne_top μ D),← ENNReal.ofReal_mul (bottom_pos ht z).le]
        exact ENNReal.ofReal_le_ofReal (by rw [div_eq_mul_one_div]; exact hh)
      _ = ∫⁻ ω, D.indicator (fun _ => ENNReal.ofReal (bottom t z)) ω ∂μ := by
        rw [lintegral_indicator_const hm]
      _ ≤ _ := by
        apply lintegral_mono_ae
        filter_upwards [matrix_good B ht a l] with ω hω
        by_cases hd : ω ∈ D
        · rw [indicator_of_mem hd]
          exact bottom_le B ht hl hr a z ω hω (lt_of_not_ge hd)
        · rw [indicator_of_not_mem hd]; exact zero_le _
  have hs : ENNReal.ofReal (bottom t z/1024) ≤ series B (2*t) a z.2.2 (z.1,z.2.1) :=
    hi.trans (ENNReal.le_tsum (f := fun j => single B (2*t) a (winding (z.2.2-a) j) (z.1,z.2.1)) n)
  simpa [profile,ENNReal.toReal_ofReal (div_nonneg (bottom_pos ht z).le (by norm_num : (0:ℝ) ≤ 1024))]
    using ENNReal.toReal_mono (finite_series B hB (by positivity) _ _ _) hs

end Regularity

end Sew

end Lift
end Vision
end BridgeSpectrum

