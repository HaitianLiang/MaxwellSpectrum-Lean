import WideLaw

/-! Gaussian concentration in a neighbourhood of the initial position modulo the angular period. -/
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

def remote (z : Pose) (δ : ℝ) := {y : Pose | ∀ n, δ ≤ dist (shifted n y) z}

theorem remote_meas (z : Pose) (δ : ℝ) : MeasurableSet (remote z δ) := by
  unfold remote
  rw [setOf_forall]
  exact MeasurableSet.iInter fun n => (isClosed_le continuous_const
    (show Continuous (fun y => dist (shifted n y) z) by unfold shifted; fun_prop)).measurableSet

theorem distance_sq {δ : ℝ} (hd : 0 < δ) {z y : Pose} (h : y ∈ remote z δ) (n : ℤ) :
    δ^2 ≤ (inc z.2.2 n y)^2 + ((y.1-z.1)^2+(y.2.1-z.2.1)^2) := by
  have he := pow_le_pow_left₀ hd.le (h n) 2
  rw [dist_eq_norm,Prod.norm_def,Prod.norm_def] at he
  simp only [shifted,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,
    show y.2.2+n*π-z.2.2=inc z.2.2 n y by unfold inc winding; ring] at he
  rcases max_choice |y.1-z.1| (max |y.2.1-z.2.1| |inc z.2.2 n y|) with ha|ha
  · rw [ha,sq_abs] at he; linarith [sq_nonneg (inc z.2.2 n y),sq_nonneg (y.2.1-z.2.1)]
  rw [ha] at he
  rcases max_choice |y.2.1-z.2.1| |inc z.2.2 n y| with hb|hb <;> rw [hb,sq_abs] at he <;>
    linarith [sq_nonneg (inc z.2.2 n y),sq_nonneg (y.1-z.1),sq_nonneg (y.2.1-z.2.1)]

def escapeCost (t δ : ℝ) := 2*√2*exp (-(δ^2)/(4*t))

theorem escape_pos (t δ : ℝ) : 0 < escapeCost t δ := by unfold escapeCost; positivity

theorem escape_limit (δ : ℝ) (hd : 0 < δ) :
    Tendsto (fun u => escapeCost (2*u) δ) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun u : ℝ => -(δ^2)/(4*(2*u))) (𝓝[>] 0) atBot := by
    simp_rw [show ∀ u : ℝ, -(δ^2)/(4*(2*u)) = -(δ^2/8)*u⁻¹ by intro u; ring]
    exact tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg (by exact neg_lt_zero.mpr (by positivity))
  simpa only [escapeCost,mul_zero] using (Real.tendsto_exp_atBot.comp ht).const_mul (2*√2)

theorem escape_single {δ t l : ℝ} {M : Sym} (hm : good M) (tr : M.a+M.d=1)
    (ht : 0 < t) (x y : ℝ) (he : δ^2 ≤ l^2+(x^2+y^2)) :
    kernel1 (2*t) l * spatial (2*t) M x y ≤ ENNReal.ofReal (escapeCost t δ) *
      (kernel1 (4*t) l * spatial (4*t) M x y) := by
  let Q := quadratic (dual M) x y
  have h₀ := hm.2.2
  have he' : exp (-(l^2)/(2*t)) * exp (-Q/(2*t)) ≤
      exp (-(δ^2)/(4*t)) * (exp (-(l^2)/(4*t))*exp (-Q/(4*t))) := by
    simp only [← exp_add,exp_le_exp]
    have h : δ^2 ≤ l^2+Q := he.trans (add_le_add le_rfl (dual_lower hm tr x y))
    have h' : -(2*(l^2+Q))/(4*t) ≤ -(δ^2+(l^2+Q))/(4*t) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    convert h' using 1 <;> ring
  have hs : √(π*(4*t)) = √2 * √(π*(2*t)) := by rw [← sqrt_mul (by norm_num)]; congr 1; ring
  unfold kernel1 spatial escapeCost
  simp only [← ENNReal.ofReal_mul (show 0 ≤ 1/(π*(2*t)*√M.det) by positivity),
    ← ENNReal.ofReal_mul (show 0 ≤ 1/(π*(4*t)*√M.det) by positivity)]
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hv := mul_le_mul_of_nonneg_left he' (show 0 ≤ (√(π*(2*t)))⁻¹ * (1/(π*(2*t)*√M.det))
    by positivity)
  rw [hs]
  refine le_trans (le_of_eq ?_) (hv.trans (le_of_eq ?_))
  · unfold Q; ring
  · unfold Q; field_simp; ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (B : PinnedGaussian μ)
    [IsProbabilityMeasure μ] {δ t : ℝ} {z y : Pose}
omit [IsProbabilityMeasure μ] in
theorem escape_pointwise (ht : 0 < t) (hd : 0 < δ) (hy : y ∈ remote z δ) :
    transition B t z y ≤ ENNReal.ofReal (escapeCost t δ) * wide B t z y := by
  rw [wide,← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro n
  let l := inc z.2.2 n y
  let q := (y.1-z.1,y.2.1-z.2.1)
  have H (T : ℝ) : kernel1 T l ≠ ⊤ := ENNReal.ofReal_ne_top
  change single B (2*t) z.2.2 l q ≤ _ * wideTerm B t z.2.2 l q
  rw [single,averaged,wideTerm,← lintegral_const_mul' _ _ (H _),
    ← lintegral_const_mul' _ _ (H _),← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [matrix_good B ht z.2.2 l] with ω hω
  rw [plane,show 2*t/2=t by ring]
  exact escape_single hω (unit_trace (leg_continuous B t z.2.2 l ω)) ht _ _ (distance_sq hd hy n)

theorem remote_mass (ht : 0 < t) (hd : 0 < δ) (z : Pose) :
    (flow B z t).real (remote z δ) ≤ escapeCost (2*t) δ := by
  rw [measureReal_def,flow,if_neg ht.ne',withDensity_apply _ (remote_meas z δ)]
  have he : (∫⁻ y in remote z δ, transition B (2*t) z y ∂base) ≤
      ENNReal.ofReal (escapeCost (2*t) δ) := by
    calc
      _ ≤ ∫⁻ y in remote z δ, ENNReal.ofReal (escapeCost (2*t) δ) * wide B (2*t) z y ∂base :=
        setLIntegral_mono' (remote_meas z δ) fun _ h => escape_pointwise B (by positivity) hd h
      _ ≤ ∫⁻ y, ENNReal.ofReal (escapeCost (2*t) δ) * wide B (2*t) z y ∂base :=
        setLIntegral_le_lintegral _ _
      _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,wide_unit B (by positivity),mul_one]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans (ENNReal.toReal_ofReal (escape_pos _ _).le).le

end Regularity
end Sew
end Lift
end Vision
end BridgeSpectrum
