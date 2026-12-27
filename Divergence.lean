import ChartFTC
/-! Zero flux for both visual vector fields on the fundamental chart. -/
noncomputable section
open Real MeasureTheory Filter
open scoped Topology
namespace BridgeSpectrum
namespace Vision

def differentiate (i : Fin 2) (f : Pose → ℝ) (z : Pose) :=
  fderiv ℝ f z (direction i z)

theorem differentiate_mul {f g : Pose → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (i : Fin 2) (x : Pose) :
    differentiate i (fun y => f y * g y) x =
      f x * differentiate i g x + g x * differentiate i f x := by
  unfold differentiate
  rw [fderiv_mul (hf.differentiable le_rfl _) (hg.differentiable le_rfl _)]
  rfl

theorem test_C1 (f : smooth) : ContDiff ℝ 1 f.val := f.property.1.of_le (by simp)

theorem continuous_diff {f : Pose → ℝ} (hf : ContDiff ℝ 1 f) (i : Fin 2) :
    Continuous (differentiate i f) :=
  (hf.continuous_fderiv le_rfl).clm_apply (direction_continuous i)

namespace Spatial
variable {f : Pose → ℝ} {R : ℝ} (h : Spatial f R)
include h

theorem dir_integrable (i : Fin 2) : Integrable (differentiate i f) base := by
  apply base_integrable (continuous_diff h.C1 i) (R := R)
  intro x hx
  rw [differentiate,h.outside_deriv hx,ContinuousLinearMap.zero_apply]

theorem dx_int : Integrable (dx f) base := by
  apply base_integrable ((h.C1.continuous_fderiv le_rfl).clm_apply continuous_const) (R := R)
  intro x hx
  rw [h.outside_deriv hx,ContinuousLinearMap.zero_apply]

theorem dy_int : Integrable (dy f) base := by
  apply base_integrable ((h.C1.continuous_fderiv le_rfl).clm_apply continuous_const) (R := R)
  intro x hx
  rw [h.outside_deriv hx,ContinuousLinearMap.zero_apply]

theorem weighted_x {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) :
    Spatial (fun x : Pose => u x.2.2 * f x) R ∧
      ∀ x : Pose, dx (fun y : Pose => u y.2.2 * f y) x = u x.2.2 * dx f x := by
  have hC : ContDiff ℝ 1 (fun x : Pose => u x.2.2 * f x) :=
    (hu.comp (contDiff_snd.comp contDiff_snd)).mul h.C1
  refine ⟨⟨hC,fun x hx => by rw [h.outside x hx,mul_zero]⟩,?_⟩
  rintro ⟨x,y,t⟩
  have hx := (hasDerivAt_id' x).prodMk (hasDerivAt_const x (y,t))
  have ht := (hC.differentiable le_rfl _).hasFDerivAt.comp_hasDerivAt x hx
  have hf := (h.C1.differentiable le_rfl _).hasFDerivAt.comp_hasDerivAt x hx
  exact ht.unique (hf.const_mul (u t))

theorem weighted_y {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) :
    Spatial (fun x : Pose => u x.2.2 * f x) R ∧
      ∀ x : Pose, dy (fun y : Pose => u y.2.2 * f y) x = u x.2.2 * dy f x := by
  have hC : ContDiff ℝ 1 (fun x : Pose => u x.2.2 * f x) :=
    (hu.comp (contDiff_snd.comp contDiff_snd)).mul h.C1
  refine ⟨⟨hC,fun x hx => by rw [h.outside x hx,mul_zero]⟩,?_⟩
  rintro ⟨x,y,t⟩
  have hy := (hasDerivAt_const y x).prodMk ((hasDerivAt_id' y).prodMk (hasDerivAt_const y t))
  have ht := (hC.differentiable le_rfl _).hasFDerivAt.comp_hasDerivAt y hy
  have hf := (h.C1.differentiable le_rfl _).hasFDerivAt.comp_hasDerivAt y hy
  exact ht.unique (hf.const_mul (u t))

theorem horizontal_zero : (∫ z, differentiate 0 f z ∂base) = 0 := by
  obtain ⟨h₁,e₁⟩ := h.weighted_x Real.contDiff_cos
  obtain ⟨h₂,e₂⟩ := h.weighted_y Real.contDiff_sin
  have hd (z : Pose) : direction 0 z =
      cos z.2.2 • ((1,0,0):Pose) + sin z.2.2 • ((0,1,0):Pose) := by
    ext <;> simp [direction]
  have hx : differentiate 0 f = fun z =>
      dx (fun u => cos u.2.2 * f u) z + dy (fun u => sin u.2.2 * f u) z := by
    funext z
    rw [e₁,e₂,differentiate,hd,map_add,map_smul,map_smul]
    rfl
  rw [hx,integral_add h₁.dx_int h₂.dy_int,h₁.x_zero,h₂.y_zero,add_zero]

theorem no_flux (hp : ∀ x, f (translate x) = f x) (i : Fin 2) :
    (∫ z, differentiate i f z ∂base) = 0 := by
  fin_cases i
  · exact h.horizontal_zero
  · exact h.t_zero hp
end Spatial

/-- A strictly positive C¹ density on the periodic lift. -/
structure Weight (w : Pose → ℝ) : Prop where
  pos : ∀ x, 0 < w x
  C1 : ContDiff ℝ 1 w
  period : ∀ x, w (translate x) = w x

namespace Weight
variable {w : Pose → ℝ} (hw : Weight w)
include hw

theorem spatial_mul (f : smooth) : ∃ R, Spatial (fun x => w x*f.val x) R := by
  obtain ⟨R,hR⟩ := f.property.2.2
  exact ⟨R,hw.C1.mul (test_C1 f), fun x hx => by rw [hR _ hx,mul_zero]⟩

theorem parts (i : Fin 2) (f g : smooth) :
    (∫ x, w x * (action i f x * g.val x) ∂base) =
    ∫ x, w x * (f.val x * (-differentiate i (fun y => w y*g.val y) x / w x)) ∂base := by
  let q := fun y => w y*g.val y
  obtain ⟨R,hR⟩ := hw.spatial_mul g
  have hf : Spatial (fun x => f.val x * q x) R :=
    ⟨(test_C1 f).mul hR.C1,fun x hx => by unfold q; rw [hR.outside _ hx,mul_zero]⟩
  have hp : ∀ x, (f.val (translate x) * q (translate x)) = f.val x * q x := by
    intro x; unfold q; rw [hw.period,f.property.2.1,g.property.2.1]
  have hz := hf.no_flux hp i
  have h1 : Integrable (fun x => f.val x * differentiate i q x) base := by
    apply base_integrable ((test_C1 f).continuous.mul (continuous_diff hR.C1 i)) (R := R)
    intro x hx
    rw [differentiate,show fderiv ℝ q x = 0 from hR.outside_deriv hx,
      ContinuousLinearMap.zero_apply,mul_zero]
  have h2 : Integrable (fun x => q x * differentiate i f.val x) base := by
    apply base_integrable (hR.C1.continuous.mul (continuous_diff (test_C1 f) i)) (R := R)
    intro x hx; rw [hR.outside x hx,zero_mul]
  have he : differentiate i (fun x => f.val x * q x) =
      fun x => f.val x * differentiate i q x + q x * differentiate i f.val x :=
    funext (differentiate_mul (test_C1 f) hR.C1 i)
  rw [he,integral_add h1 h2] at hz
  calc
    _ = ∫ x, q x * differentiate i f.val x ∂base := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        change w x * (differentiate i f.val x * g.val x) = w x*g.val x * _
        ring
    _ = -(∫ x, f.val x * differentiate i q x ∂base) := by linarith
    _ = _ := by
      rw [← integral_neg]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        have hx := hw.pos x
        change -(f.val x * differentiate i q x) = w x * (f.val x * (-differentiate i q x / w x))
        field_simp
        ring
end Weight
end Vision
end BridgeSpectrum
