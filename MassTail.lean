import MassDilation

/-! Spatial exponential moments and an exterior bound for functions evaluated after contracting the spatial coordinates. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


def exterior (n : ℕ) (R : ℝ) := {z : State n | R ≤ ‖z.val.2‖}

theorem exterior_meas (n : ℕ) (R : ℝ) : MeasurableSet (exterior n R) :=
  measurableSet_le measurable_const measurable_subtype_coe.snd.norm

def spatialFactor (n : ℕ) := (2:ℝ) ^ spatialDim n

theorem contracted_tail (hn : 3 ≤ n) {T R : ℝ} (ht : 0 < T) (hr : 0 ≤ R)
    {g : Full n → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ z in exterior n R, g (shrinkPoint (1/2) z.val) ∂maxwellMeasure hn T) ≤
      ENNReal.ofReal (exp (-(3/2)*R^2/T) * spatialFactor n) *
        (∫⁻ z, g z.val ∂maxwellMeasure hn T) := by
  have h := dilation_law hn ht (by norm_num : (0:ℝ) < 1/2) (by norm_num) hg
  have he : ((1/2 : ℝ)^spatialDim n)⁻¹ = spatialFactor n := by
    unfold spatialFactor
    rw [← inv_pow]
    norm_num
  rw [he] at h
  rw [ENNReal.ofReal_mul (exp_pos _).le,mul_assoc]
  refine le_trans ?_ (mul_le_mul_left' h _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans ?_ (setLIntegral_le_lintegral (exterior n R) _)
  apply setLIntegral_mono' (exterior_meas n R)
  intro z hz
  have ha := (pow_le_pow_left₀ hr (show R ≤ ‖z.val.2‖ from hz) 2).trans
    (spatial_sq_bound hn z.val.2)
  rw [← mul_assoc]
  apply le_mul_of_one_le_left'
  rw [tiltSpace,← ENNReal.ofReal_pow (exp_pos _).le,← ENNReal.ofReal_mul (exp_pos _).le,
    ← exp_nat_mul,← exp_add,ENNReal.one_le_ofReal,one_le_exp_iff]
  norm_num
  field_simp
  exact div_nonneg (by linarith [mul_le_mul_of_nonneg_right ha ht.le]) (by positivity)

theorem spatial_tail (hn : 3 ≤ n) {T R : ℝ} (ht : 0 < T) (hr : 0 ≤ R) :
    (maxwellMeasure hn T).real (exterior n R) ≤ exp (-(3/2)*R^2/T) * spatialFactor n := by
  haveI := maxwell_probability hn ht
  have h := contracted_tail hn ht hr (measurable_const (a := (1:ℝ≥0∞)))
  simp only [lintegral_const,measure_univ,one_mul,mul_one,Measure.restrict_apply_univ] at h
  have hv := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (by unfold spatialFactor; positivity)] at hv
  exact hv

theorem spatial_tail_decay (hn : 3 ≤ n) {R u : ℝ} (hr : 0 ≤ R) (hu : u < (3/2)*R^2) :
    Tendsto (fun T => exp (u/T) * (maxwellMeasure hn T).real (exterior n R))
      (𝓝[>] 0) (𝓝 0) := by
  have h := (halfpower_decay 0 (sub_neg.mpr hu)).mul_const (spatialFactor n)
  simp only [zero_mul,pow_zero,div_one] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => mul_nonneg (exp_pos _).le measureReal_nonneg) ?_
  filter_upwards [self_mem_nhdsWithin] with T ht
  refine (mul_le_mul_of_nonneg_left (spatial_tail hn ht hr) (exp_pos _).le).trans (le_of_eq ?_)
  rw [← mul_assoc,← exp_add,← add_div]
  congr 3
  ring

end Roots
end MaxwellNetwork
