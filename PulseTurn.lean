import PulsePosterior

/-! Continuity estimates for the covariance determinant and the adjugate quadratic form on a common path. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


theorem pulse_sin (x y : ℝ) : |sin x-sin y| ≤ |x-y| := by
  rw [sin_sub_sin,abs_mul,abs_mul]
  refine (mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)).trans
    ((mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (abs_nonneg _)).trans ?_)
  rw [abs_div]; norm_num; linarith

theorem pulse_cos (x y : ℝ) : |cos x-cos y| ≤ |x-y| := by
  simpa [sin_pi_div_two_sub] using pulse_sin (π/2-x) (π/2-y) |>.trans
    (show |π/2-x-(π/2-y)| ≤ |x-y| by rw [show π/2-x-(π/2-y)= -(x-y) by ring,abs_neg])

theorem pulse_sq {x y X Y : ℝ} (h : |x-y| ≤ X) (hu : |x|+|y| ≤ Y) :
    |x^2-y^2| ≤ X*Y := by
  rw [sq_sub_sq,abs_mul]
  exact mul_le_mul ((abs_add_le _ _).trans hu) h (abs_nonneg _) ((by positivity : 0 ≤ |x|+|y|).trans hu)
    |>.trans_eq (mul_comm _ _)

theorem pulse_det {φ ψ : ℝ → ℝ} (hf : Continuous φ) (hg : Continuous ψ)
    {u : ℝ} (h : ∀ s ∈ unitTime, |φ s-ψ s| ≤ u) :
    |(covariance φ).det - (covariance ψ).det| ≤ 2*u := by
  have he : ∀ᵐ z ∂squareLaw, z.1 ∈ unitTime ∧ z.2 ∈ unitTime :=
    (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)).and
      (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc))
  have ha : ∀ᵐ z ∂squareLaw, |Sew.turn φ z - Sew.turn ψ z| ≤ (u+u)*2 := by
    filter_upwards [he] with z hz
    apply pulse_sq _ (by linarith [abs_sin_le_one (φ z.2-φ z.1),abs_sin_le_one (ψ z.2-ψ z.1)])
    refine (pulse_sin _ _).trans ?_
    rw [show φ z.2-φ z.1-(ψ z.2-ψ z.1) = φ z.2-ψ z.2-(φ z.1-ψ z.1) by ring]
    exact (abs_sub _ _).trans (add_le_add (h _ hz.2) (h _ hz.1))
  have hh := (abs_integral_le_integral_abs (μ := squareLaw)
    (f := fun z => Sew.turn φ z - Sew.turn ψ z)).trans
      (integral_mono_ae ((turn_int hf).sub (turn_int hg)).abs (integrable_const _) ha)
  rw [integral_sub (turn_int hf) (turn_int hg),turn_formula hf,turn_formula hg,
    ← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hh
  simp [integral_const,measureReal_def] at hh
  linarith

theorem pulse_component {x y a b u R : ℝ} (_hu : 0 ≤ u)
    (hx : |x| ≤ R) (hb : |b| ≤ 1) (hd : |x-y| ≤ u) (he : |a-b| ≤ u) :
    |x*a-y*b| ≤ R*u+u := by
  rw [show x*a-y*b=x*(a-b)+(x-y)*b by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul hx he (abs_nonneg _) ((abs_nonneg _).trans hx))
    ((mul_le_of_le_one_right (abs_nonneg _) hb).trans hd)

end Roots
end MaxwellNetwork
