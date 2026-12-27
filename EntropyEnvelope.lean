import EntropyRemainder

/-! A uniform integrable relative entropy majorant without a lower bound for the heat kernel. -/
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

variable {k : Pose → ℝ} {L : ℝ}

structure Control (k : Pose → ℝ) (L : ℝ) : Prop where
  smooth : ContDiff ℝ 2 k
  pos : ∀ z, 0 < k z
  per : ∀ z, k (translate z) = k z
  bound : ∀ z, k z * gain k z ^ 4 ≤ L

theorem Control.jet (h : Control k L) (z : Pose) : Jet k z L := by
  obtain ⟨he,hj⟩ := gain_spec h.smooth (h.pos z)
  exact hj.mono ((mul_le_mul_of_nonneg_left (le_self_pow₀ he (by norm_num)) (h.pos z).le).trans (h.bound z))

theorem Control.sqrt_grad (h : Control k L) (z : Pose) :
    ‖fderiv ℝ (fun y => √(k y)) z‖ ≤ √L := by
  have hp := h.pos z
  obtain ⟨hg,hj⟩ := gain_spec h.smooth hp
  have hs : (√(k z) * gain k z)^2 ≤ L := by
    rw [mul_pow,sq_sqrt hp.le]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hg (by norm_num : 2 ≤ 4)) hp.le).trans (h.bound z)
  have hb := Real.le_sqrt_of_sq_le hs
  rw [((d₁ h.smooth z).hasFDerivAt.sqrt hp.ne').fderiv,norm_smul (1/(2*√(k z))) (fderiv ℝ k z),
    Real.norm_of_nonneg (by positivity : 0 ≤ 1/(2*√(k z))),one_div,inv_mul_le_iff₀ (by positivity)]
  refine hj.fst.trans ?_
  have hx := mul_le_mul_of_nonneg_left hb (sqrt_nonneg (k z))
  rw [← mul_assoc,mul_self_sqrt hp.le] at hx
  nlinarith [mul_nonneg (sqrt_nonneg (k z)) (sqrt_nonneg L)]

def ent (k : Pose → ℝ) (z : Pose) := k z * log (k z)

theorem Control.ent_bound (h : Control k L) (z : Pose) : ‖ent k z‖ ≤ 1+L^2 := by
  have hp := h.pos z
  have hu : k z ≤ L := (le_abs_self _).trans (h.jet z).val
  rw [ent,Real.norm_eq_abs,abs_le]
  constructor
  · have hl := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.mpr hp)) hp.le
    rw [Real.log_inv,mul_sub,mul_inv_cancel₀ hp.ne'] at hl
    nlinarith [sq_nonneg L]
  · nlinarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hp) hp.le,
      pow_le_pow_left₀ hp.le hu 2]

theorem Control.ent_cont (h : Control k L) : Continuous (ent k) :=
  h.smooth.continuous.mul (h.smooth.continuous.log fun z => (h.pos z).ne')

def cushion (r h : ℝ) := r+2*h

theorem cushion_limit {x : ℝ → ℝ} {r d : ℝ} (hr : 0 < r) (hx : Tendsto x (𝓝[>] 0) (𝓝 r))
    (hd : Tendsto (fun h => (x h-r)/sigma h) (𝓝[>] 0) (𝓝 d)) :
    Tendsto (fun h => remH (x h) (cushion r h)/h) (𝓝[>] 0) (𝓝 (d^2/r)) := by
  refine remH_limit hr hx (by simpa [cushion] using to_zero.const_add r) ?_
  have he := hd.sub sigma_limit
  rw [sub_zero] at he
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hs := (sigma_pos hh).ne'
  unfold cushion
  field_simp
  linarith [sigma_sq hh]

theorem cushioned_bound {x r h D : ℝ} (hx : 0 < x) (hr : 0 < r) (hh : 0 < h)
    (hD : 1 ≤ D) (he : |√x-√r| ≤ D*sigma h) :
    ‖remH x (cushion r h)/h‖ ≤ 128*D^4 := by
  let b := cushion r h
  have hb : 0 < b := by unfold b cushion; positivity
  have hs := sigma_pos hh
  have eb : b = r+sigma h^2 := by rw [sigma_sq hh]; rfl
  have he' : |√r - √b| ≤ sigma h := by
    have ha : √r ≤ √b := sqrt_le_sqrt (by rw [eb]; linarith [sq_nonneg (sigma h)])
    have hc : √b ≤ √r+sigma h := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by positivity,by rw [eb,add_sq,sq_sqrt hr.le]; nlinarith [Real.sqrt_nonneg r]⟩
    rw [abs_le]; constructor <;> linarith
  have h₁ : |√x-√b| ≤ 2*D*sigma h :=
    (abs_sub_le _ (√r) _).trans (by nlinarith)
  have h₂ : √x+√b ≤ 4*D*√b := by
    have h₀ : sigma h ≤ √b := Real.le_sqrt_of_sq_le (by rw [eb]; linarith)
    nlinarith [le_abs_self (√x-√b),mul_le_mul_of_nonneg_left h₀ (by linarith : 0 ≤ D)]
  have h₃ : |x-b| ≤ 8*D^2*sigma h*√b := by
    rw [show x-b = (√x-√b)*(√x+√b) by
      nlinarith [Real.sq_sqrt hx.le,Real.sq_sqrt hb.le],abs_mul,abs_of_nonneg
        (show 0 ≤ √x+√b by positivity)]
    exact (mul_le_mul h₁ h₂ (by positivity) (by nlinarith)).trans_eq (by ring)
  change ‖remH x b/h‖ ≤ _
  rw [Real.norm_of_nonneg (div_nonneg (remH_nn hx hb) hh.le),div_le_iff₀ hh]
  refine (remH_upper hx hb).trans ((div_le_iff₀ hb).mpr ?_)
  have h₄ := pow_le_pow_left₀ (abs_nonneg _) h₃ 2
  rw [sq_abs,mul_pow,sq_sqrt hb.le,mul_pow,sigma_sq hh] at h₄
  exact h₄.trans_eq (by ring)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (A : Wiener μ)

theorem rem_bound (hk : Control k L) (z : Pose) {h : ℝ} (hh : 0 < h) :
    ∀ᵐ w ∂sampleLaw μ, ‖remH (k (draw A (2*h) z w)) (cushion (k z) h)/h‖ ≤
      128*(1+√L)^4*envelope A w^4 := by
  have hd : Differentiable ℝ (fun z => √(k z)) := (d₁ hk.smooth).sqrt fun y => (hk.pos y).ne'
  filter_upwards [increment_bound A (z := z) hh hd hk.sqrt_grad] with w hw
  have he := env_one A w
  have he' : 0 < envelope A w := by linarith
  have hD : 1 ≤ (1+√L)*envelope A w := one_le_mul_of_one_le_of_one_le
    (by linarith [sqrt_nonneg L]) he
  rw [mul_assoc (128:ℝ),← mul_pow]
  apply cushioned_bound (hk.pos _) (hk.pos _) hh hD
  exact hw.trans (by nlinarith [mul_pos he' (sigma_pos hh)])

end Regularity
end Sew
end Lift
end Vision
end BridgeSpectrum
