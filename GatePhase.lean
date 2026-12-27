import SechProfile

/-! A single periodic transition argument centered at the two actual moving gates. -/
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

open scoped ContDiff
open Pair.Rotating

def phase (t r x : ℝ) := -(sin (2*x+t*r)+sin (t*r))/(2*t)

theorem phase_smooth (t r : ℝ) : ContDiff ℝ ∞ (phase t r) :=
  (((((contDiff_const.mul contDiff_id).add contDiff_const).sin).add contDiff_const).neg).div_const _

theorem phase_period (t r x : ℝ) : phase t r (x+π) = phase t r x := by
  rw [phase,show 2*(x+π)+t*r = 2*x+t*r+2*π by ring,Real.sin_add_two_pi]; rfl

theorem phase_deriv {t : ℝ} (ht : 0 < t) (r x : ℝ) :
    HasDerivAt (phase t r) (-cos (2*x+t*r)/t) x := by
  have h := ((((((hasDerivAt_id' x).const_mul 2).add_const (t*r)).sin).add_const
    (sin (t*r))).neg).div_const (2*t)
  convert h using 1
  field_simp
  ring

theorem sin_error (x y : ℝ) : |sin (x+y)-sin x| ≤ |y| := by
  rw [Real.sin_sub_sin,show x+y-x=y by ring,abs_mul,abs_mul,abs_of_pos two_pos]
  have hs : |sin (y/2)| ≤ |y|/2 := by simpa [abs_div] using
    (show |sin (y/2)| ≤ |y/2| from abs_sin_le_abs)
  have hc : |cos ((x+y+x)/2)| ≤ 1 := abs_cos_le_one _
  linarith only [hs,mul_le_mul_of_nonneg_left hc (abs_nonneg (sin (y/2)))]

theorem phase_error {t r R : ℝ} (ht : 0 < t) (hr : |r| ≤ R) (x : ℝ) :
    |2*t*phase t r x+sin (2*x)| ≤ 2*t*R := by
  rw [phase,mul_div_cancel₀ _ (by positivity : 2*t ≠ 0),
    show -(sin (2*x+t*r)+sin (t*r))+sin (2*x) = -((sin (2*x+t*r)-sin (2*x))+sin (t*r)) by ring,abs_neg]
  have hh := abs_add_le (sin (2*x+t*r)-sin (2*x)) (sin (t*r))
  have hs := sin_error (2*x) (t*r)
  have hw : |sin (t*r)| ≤ |t*r| := abs_sin_le_abs
  rw [abs_mul,abs_of_pos ht] at hs hw
  linarith only [hh,hs,hw,mul_le_mul_of_nonneg_left hr ht.le]

variable {C : ℝ} (g : Shape C) {t r R : ℝ}

def phaseSlope (t r x : ℝ) := deriv g.f (phase t r x)

theorem slope_off (ht : 0 < t) (hr : |r| ≤ R) {x : ℝ}
    (hx : x ∉ slender (2*t*(g.N+R))) : phaseSlope g t r x = 0 := by
  apply g.flat
  have h : 2*t*(g.N+R) < |sin (2*x)| := not_le.mp hx
  apply le_of_mul_le_mul_left _ (show 0 < 2*t by positivity)
  have he := abs_sub_abs_le_abs_sub (sin (2*x)) (-(2*t*phase t r x))
  rw [sub_neg_eq_add,add_comm (sin _),abs_neg,abs_mul,abs_of_pos (by positivity : 0 < 2*t)] at he
  linarith only [he,h,phase_error ht hr x]

theorem phase_match (ht : 0 < t) (hr : |r| ≤ R) (hs : 2*t*(g.N+R) ≤ 1/2)
    {z : Pose} (hz : z ∉ layer) : g.f (phase t r z.2.2) = step (1/2) z := by
  change ¬ |sin (2*z.2.2)| ≤ 1/2 at hz
  obtain ⟨h₁,h₂⟩ := abs_le.mp (phase_error ht hr z.2.2)
  rcases lt_abs.mp (not_le.mp hz) with h|h
  · rw [step_zero (by norm_num) h.le]
    apply g.left
    apply le_of_mul_le_mul_left _ (show 0 < 2*t by positivity)
    linarith
  · rw [step_one (by norm_num) (by linarith)]
    apply g.right
    apply le_of_mul_le_mul_left _ (show 0 < 2*t by positivity)
    linarith

variable {ι : Type*} {l : Filter ι} {T v w : ι → ℝ} {ρ σ : ℝ}

theorem reduced_sine (ht : Tendsto T l (𝓝[>] 0)) (hv : Tendsto v l (𝓝 ρ)) :
    Tendsto (fun i => sin (T i*v i)/T i) l (𝓝 ρ) := by
  have h := ((sinc_continuous.tendsto _).comp (angle_small ht hv)).mul hv
  rw [sinc_zero,one_mul] at h
  refine h.congr' ?_
  filter_upwards [(tendsto_nhdsWithin_iff.mp ht).2] with i hi
  have hp : 0 < T i := hi
  simp only [Function.comp_apply]
  by_cases h0 : v i = 0
  · simp [h0]
  rw [sinc_eq (mul_ne_zero hp.ne' h0)]
  field_simp; ring

theorem first_phase (ht : Tendsto T l (𝓝[>] 0)) (hw : Tendsto w l (𝓝 σ))
    (hv : Tendsto v l (𝓝 ρ)) :
    Tendsto (fun i => phase (T i) (w i) (moveAngle (T i) (v i))) l (𝓝 (-ρ)) := by
  have h := ((reduced_sine ht (hw.sub (hv.const_mul 2))).sub (reduced_sine ht hw)).div_const 2
  rw [show (σ-2*ρ-σ)/2 = -ρ by ring] at h
  refine h.congr' ?_
  filter_upwards with i
  rw [phase,moveAngle,show 2*(π/2-T i*v i)+T i*w i = T i*(w i-2*v i)+π by ring,sin_add_pi]
  ring

theorem second_phase (ht : Tendsto T l (𝓝[>] 0)) (hw : Tendsto w l (𝓝 σ))
    (hv : Tendsto v l (𝓝 ρ)) :
    Tendsto (fun i => phase (T i) (w i) (-(T i*(w i+v i)))) l (𝓝 ρ) := by
  have h := ((reduced_sine ht (hw.add (hv.const_mul 2))).sub (reduced_sine ht hw)).div_const 2
  rw [show (σ+2*ρ-σ)/2 = ρ by ring] at h
  refine h.congr' ?_
  filter_upwards with i
  rw [phase,show 2* -(T i*(w i+v i))+T i*w i = -(T i*(w i+2*v i)) by ring,sin_neg]
  ring

end Trial
end Lift
end Vision
end BridgeSpectrum
