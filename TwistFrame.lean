import TwistNoise

/-! Pointwise rotation correction to the transported horizontal energy. -/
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

theorem S_mix (k : Pose → ℝ) (z u v : Pose) (a b : ℝ) :
    S k z (a • u+b • v) = a*S k z u+b*S k z v := by
  simp only [S,scoreAt,map_add,map_smul,smul_eq_mul]
  ring

theorem rotate_X (k : Pose → ℝ) (z y : Pose) (δ : ℝ) (hy : y.2.2 = z.2.2+δ) :
    S k y (direction 0 y)^2 = S k y (direction 0 z)^2 +
      2*(cos δ*sin δ)*crossS k (direction 0 z) (Y z) y + sin δ^2*
        (crossS k (Y z) (Y z) y - crossS k (direction 0 z) (direction 0 z) y) := by
  have e : direction 0 y = cos δ • direction 0 z + sin δ • Y z := by
    ext <;> simp [direction,Y,hy,cos_add,sin_add] <;> ring
  rw [e,S_mix]
  unfold crossS
  linear_combination S k y (direction 0 z)^2 * sin_sq_add_cos_sq δ

theorem gamma_eq {k : Pose → ℝ} {L : ℝ} (hk : Control k L) (y : Pose) :
    obs gamma k y = S k y (direction 0 y)^2+S k y (direction 1 y)^2 := by
  simp only [obs,gamma,logData,S,scoreAt,mul_pow,sq_sqrt (hk.pos y).le,mul_add]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (A : Wiener μ)
    {k : Pose → ℝ} {L h : ℝ}

theorem J_speed (z : Pose) (t : ℝ) (w : Ω × Point) :
    J (speed A t z.2.2 w) = (hor A t w).1 • Y z + (-(hor A t w).2) • direction 0 z := by
  ext <;> simp [J,speed,pose,spin,Y,direction] <;> ring

def frameLoss (k : Pose → ℝ) (z y : Pose) :=
  crossS k (Y z) (Y z) y - crossS k (direction 0 z) (direction 0 z) y

def lead (k : Pose → ℝ) (h : ℝ) (z : Pose) (w : Ω × Point) :=
  angleW A h w * crossS k (direction 0 z) (Y z) z -
  (hor A (2*h) w).1 * crossS k (direction 1 z) (Y z) z +
  (hor A (2*h) w).2 * crossS k (direction 1 z) (direction 0 z) z

def adjust (k : Pose → ℝ) (h : ℝ) (z : Pose) (w : Ω × Point) :=
  2*(angleW A h w * crossInc A k h z (direction 0 z) (Y z) w -
    (hor A (2*h) w).1 * crossInc A k h z (direction 1 z) (Y z) w +
    (hor A (2*h) w).2 * crossInc A k h z (direction 1 z) (direction 0 z) w) +
    sineW A h w ^ 2 * frameLoss k z (draw A (2*h) z w) -
    S k (draw A (2*h) z w) (J (speed A (2*h) z.2.2 w)) ^ 2

theorem rotate_V (k : Pose → ℝ) (z : Pose) (h : ℝ) (w : Ω × Point) :
    let y := draw A (2*h) z w
    let Jv := J (speed A (2*h) z.2.2 w)
    S k y (direction 1 y)^2 = carried A k h z (direction 1 z) w^2 -
      2*sigma h*((hor A (2*h) w).1*crossS k (direction 1 z) (Y z) y -
        (hor A (2*h) w).2*crossS k (direction 1 z) (direction 0 z) y) -
      sigma h^2*S k y Jv^2 := by
  intro y Jv
  have e : direction 1 y = direction 1 z := rfl
  have he : carried A k h z (direction 1 z) w =
      S k y (direction 1 z) + sigma h * S k y Jv := by
    rw [carried,push,show (direction 1 z).2.2=1 from rfl,mul_one,S_linear]; rfl
  have hf : S k y Jv = (hor A (2*h) w).1 * S k y (Y z) -
      (hor A (2*h) w).2 * S k y (direction 0 z) := by
    unfold Jv
    rw [J_speed,S_mix,neg_mul,sub_eq_add_neg]
  rw [e,he,hf]
  unfold crossS
  ring

theorem adjust_identity (hk : Control k L) (hh : 0 < h) (z : Pose) (w : Ω × Point) :
    obs gamma k (draw A (2*h) z w) =
      (carried A k h z (direction 0 z) w^2 + carried A k h z (direction 1 z) w^2) +
      2*sigma h*lead A k h z w + sigma h^2*adjust A k h z w := by
  let y := draw A (2*h) z w
  let δ := sigma h*A.W w.1 1
  have e : y.2.2 = z.2.2+δ := rfl
  have he : S k y (direction 0 z) = carried A k h z (direction 0 z) w := by
    rw [carried,push,show (direction 0 z).2.2=0 from rfl,mul_zero,zero_smul,add_zero]
  have h₁ := rotate_V A k z h w
  dsimp only at h₁
  rw [gamma_eq hk,rotate_X k z y δ e,h₁,he]
  unfold adjust lead crossInc angleW sineW frameLoss
  dsimp only [y,δ]
  have hs := (sigma_pos hh).ne'
  field_simp; ring

end Regularity
end Sew
end Lift
end Vision
end BridgeSpectrum
