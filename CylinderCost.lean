import LowerLimit

/-! Uniform comparison of scaled log densities along horizontal and angular segments. -/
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

open Radial

def action {K : Kernel Pose} (p : Parameters K) (x : Pose) := p.T * log (p.density x)

def travel (x : Pose) (i : Fin 2) (a : ℝ) := x + a • direction i x

def fare (H : ℝ) (x : Pose) (a : ℝ) :=
  |a| * (H * √(2*size x+4*a^2))

theorem travel_direction (x : Pose) (i : Fin 2) (a : ℝ) :
    direction i (travel x i a) = direction i x := by
  fin_cases i <;> simp [travel,direction]

theorem travel_size (x : Pose) (i : Fin 2) (a : ℝ) :
    size (travel x i a) ≤ 2*size x+4*a^2 := by
  have h (u v : ℝ) (hv : |v| ≤ 1) : (u+a*v)^2 ≤ 2*u^2+2*a^2 := by
    have hh := pow_le_one₀ (abs_nonneg v) hv (n := 2)
    rw [sq_abs] at hh
    nlinarith only [sq_nonneg (u-a*v),mul_le_mul_of_nonneg_left hh (sq_nonneg a)]
  fin_cases i <;> simp [travel,direction,size]
  · linarith only [h x.1 _ (abs_cos_le_one x.2.2),h x.2.1 _ (abs_sin_le_one x.2.2)]
  · nlinarith [sq_nonneg x.1,sq_nonneg x.2.1]

variable {K : Kernel Pose} {p : Parameters K} {H : ℝ}

theorem travel_cost (hs : Scores p H) (hH : 0 ≤ H)
    (x : Pose) (i : Fin 2) (a : ℝ) :
    |action p (travel x i a) - action p x| ≤ fare H x a := by
  let z := fun u => travel x i (u*a)
  let F := fun u => action p (z u)
  let G := fun u => (p.T * differentiate i p.density (z u) / p.density (z u))*a
  have hd (u : ℝ) : HasDerivAt F (G u) u := by
    have hx := (ray_derivative x (direction i x) (u*a)).scomp u
      ((hasDerivAt_id' u).mul_const a)
    have he := ((((hs.smooth.differentiable (by norm_num) (z u)).hasFDerivAt.comp_hasDerivAt u
      hx).log (p.density_pos (z u)).ne').const_mul p.T)
    have hdir : direction i (z u) = direction i x := travel_direction x i (u*a)
    convert he using 1
    unfold G differentiate
    rw [hdir,map_smul,smul_eq_mul,Function.comp_apply]
    ring
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun u => (hd u).continuousAt
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope F G zero_lt_one hc.continuousOn (fun v _ => hd v)
  have h₁ : z 1 = travel x i a := by simp [z]
  have h₀ : z 0 = x := by simp [z,travel]
  simp only [F,h₁,h₀,sub_zero,div_one] at he
  rw [← he]
  have hw := p.density_pos (z u)
  have ht := p.time
  have hu' : u^2 ≤ 1 := pow_le_one₀ hu.1.le hu.2.le
  have hs' : size (z u) ≤ 2*size x+4*a^2 := by
    refine (travel_size _ _ _).trans ?_
    nlinarith only [mul_le_mul_of_nonneg_right hu' (sq_nonneg a)]
  unfold G
  rw [abs_mul,mul_comm,abs_div,abs_of_pos hw,abs_mul,abs_of_pos ht]
  refine mul_le_mul_of_nonneg_left ((div_le_iff₀ hw).mpr ?_) (abs_nonneg _)
  exact (hs.horizontal _ _).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hs') hH) hw.le)

theorem contract_action (J : LegBounds K H) (ht : p.T ≤ 1) (x : Pose)
    {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) : action p x ≤ action p (dilate x a) := by
  have hh (d : ℝ) : leg K (p.T/2) d x ≤ leg K (p.T/2) d (dilate x a) := by
    have hp := half_pos p.time
    have h := (J.mixture _ hp (by linarith) d).compare hp x ha
    refine h.trans (mul_le_of_le_one_left (leg_pos hp _ _).le (exp_le_one_iff.mpr ?_))
    exact mul_nonpos_of_nonneg_of_nonpos
      (div_nonneg (sub_nonneg.mpr (size_ge x)) (by positivity))
      (sub_nonpos.mpr (pow_le_one₀ ha.1 ha.2))
  refine mul_le_mul_of_nonneg_left (Real.log_le_log (p.density_pos x) ?_) p.time.le
  have hn := ENNReal.toReal_pos (K.norm_pos p.time origin (target p.angle))
    (K.norm_finite p.time origin (target p.angle))
  exact mul_le_mul_of_nonneg_left (mul_le_mul (hh 0) (hh p.angle)
    (leg_pos (half_pos p.time) _ _).le (leg_pos (half_pos p.time) _ _).le) (inv_pos.mpr hn).le

end Trial
end Lift
end Vision
end BridgeSpectrum
