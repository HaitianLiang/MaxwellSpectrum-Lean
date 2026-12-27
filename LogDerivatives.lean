import MixtureRatio

/-! Bound the gradient and Hessian of the logarithm before projecting onto the moving frame. -/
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
variable {k : Pose → ℝ}

theorem log_norms (hk : ContDiff ℝ 2 k) (hp : ∀ z, 0 < k z) (z : Pose) :
    ‖fderiv ℝ (fun y => log (k y)) z‖ ≤ 2 * gain k z ^ 2 ∧
    ‖fderiv ℝ (fderiv ℝ (fun y => log (k y))) z‖ ≤ 2 * gain k z ^ 2 := by
  have hb := hp z
  obtain ⟨hu,hj⟩ := gain_spec hk hb
  have he : fderiv ℝ (fun y => log (k y)) = fun y => (k y)⁻¹ • fderiv ℝ k y :=
    funext fun y => ((Real.hasDerivAt_log (hp y).ne').comp_hasFDerivAt y
      (d₁ hk y).hasFDerivAt).fderiv
  have h (r : ℝ) (hr : r ≤ k z * gain k z) : ‖(k z)⁻¹‖ * r ≤ gain k z := by
    rw [Real.norm_of_nonneg (inv_pos.mpr hb).le, inv_mul_le_iff₀ hb]
    exact hr
  have h₁ := h _ hj.fst
  have h₂ := h _ hj.snd
  rw [he]
  constructor
  · exact (norm_smul (k z)⁻¹ (fderiv ℝ k z)).le.trans (h₁.trans (by nlinarith))
  · refine (smul_est ((hasDerivAt_inv hb.ne').comp_hasFDerivAt z (d₁ hk z).hasFDerivAt)
      (d₂ hk z).hasFDerivAt).trans ?_
    have hx := pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) h₁ 2
    rw [mul_pow,← norm_pow,inv_pow] at hx
    have he' := norm_smul (-(k z ^ 2)⁻¹) (fderiv ℝ k z)
    rw [norm_neg] at he'
    simp only [Function.comp_apply]
    refine (add_le_add h₂ (mul_le_mul_of_nonneg_right he'.le (norm_nonneg _))).trans ?_
    linarith only [hx,mul_le_mul_of_nonneg_left hu (zero_le_one.trans hu)]

theorem unit_frame (z : Pose) :
    ‖direction 0 z‖ ≤ 1 ∧ ‖direction 1 z‖ ≤ 1 ∧ ‖Y z‖ ≤ 1 := by
  simp [direction,Y,Prod.norm_def,Real.norm_eq_abs,Real.abs_sin_le_one,Real.abs_cos_le_one]

def boundedData (d : Derivatives) (R : ℝ) : Prop :=
  |d.x| ≤ R ∧ |d.v| ≤ R ∧ |d.y| ≤ R ∧ |d.xx| ≤ R ∧
  |d.xv| ≤ R ∧ |d.vv| ≤ R ∧ |d.yv| ≤ R ∧ |d.xy| ≤ R

theorem data_bound (hk : ContDiff ℝ 2 k) (hp : ∀ z, 0 < k z) (z : Pose) :
    boundedData (logData k z) (2 * gain k z ^ 2) := by
  let f := fun y => log (k y)
  obtain ⟨h,g⟩ := log_norms hk hp z
  have H {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (L : Pose →L[ℝ] E) (v : Pose) (hv : ‖v‖ ≤ 1) : ‖L v‖ ≤ ‖L‖ :=
    (L.le_opNorm v).trans (mul_le_of_le_one_right (norm_nonneg _) hv)
  have h₁ (u : Pose) (hu : ‖u‖ ≤ 1) : |fderiv ℝ f z u| ≤ 2*gain k z^2 :=
    (H _ _ hu).trans h
  have h₂ (u v : Pose) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
      |fderiv ℝ (fderiv ℝ f) z u v| ≤ 2*gain k z^2 :=
    (H _ _ hv).trans ((H _ _ hu).trans g)
  obtain ⟨hx,hv,hy⟩ := unit_frame z
  exact ⟨h₁ _ hx,h₁ _ hv,h₁ _ hy,h₂ _ _ hx hx,h₂ _ _ hx hv,h₂ _ _ hv hv,
    h₂ _ _ hy hv,h₂ _ _ hx hy⟩

def observables : Set (Derivatives → ℝ) := {gamma,extra,iter,iterExtra}

theorem obs_bound {d : Derivatives} {R : ℝ} (h : boundedData d R)
    {g : Derivatives → ℝ} (hg : g ∈ observables) : |g d| ≤ 12 * R^2 := by
  obtain ⟨hx,hv,hy,hxx,hxv,hvv,hyv,hxy⟩ := h
  have H (a : ℝ) (ha : |a| ≤ R) : a^2 ≤ R^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ha 2
  have H' (a b : ℝ) (ha : |a| ≤ R) (hb : |b| ≤ R) : |a*b| ≤ R^2 := by
    rw [abs_mul,pow_two]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
  have hh : (d.xv+d.y)^2 ≤ 4*R^2 := by linarith only [H _ hxv,H _ hy,sq_nonneg (d.xv-d.y)]
  have hm := abs_le.mp (H' _ _ hx hyv)
  have hn := abs_le.mp (H' _ _ hv hxy)
  simp only [observables,mem_insert_iff,mem_singleton_iff] at hg
  rcases hg with rfl|rfl|rfl|rfl
  · rw [gamma, abs_of_nonneg (by positivity)]
    linarith only [H _ hx,H _ hv,sq_nonneg R]
  · rw [extra, abs_of_nonneg (by positivity)]
    linarith only [H _ hx,H _ hy,sq_nonneg R]
  · rw [iter,abs_le]; constructor
    · linarith only [hm.1,hn.2,H _ hx,sq_nonneg R,sq_nonneg d.xx,
        sq_nonneg d.xv,sq_nonneg (d.xv+d.y),sq_nonneg d.vv]
    · linarith only [hm.2,hn.1,hh,H _ hxx,H _ hxv,H _ hvv,sq_nonneg d.x,sq_nonneg R]
  · rw [iterExtra,abs_of_nonneg (by positivity)]
    linarith only [H _ hxx,H _ hxy,H _ hxv,H _ hyv,sq_nonneg R]

end Regularity
end Sew
end Lift
end Vision
end BridgeSpectrum
