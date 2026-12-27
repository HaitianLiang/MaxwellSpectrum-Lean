import Plateau

/-! Localization by splitting a finite weighted L² norm on a cylinder and its complement. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
open Pair.Rotating

open Pair
open scoped RealInnerProductSpace
variable {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {S D : Set X}

def coarse (ν : Measure X) [IsFiniteMeasure ν] (hS : MeasurableSet S) (a z : ℝ) :=
  a • ind ν hS + z • ind ν hS.compl

def squareOn (D : Set X) (f : Lp ℝ 2 ν) := ∫ x in D, (f x)^2 ∂ν

omit [IsFiniteMeasure ν] in
theorem sq_split (hD : MeasurableSet D) (f : Lp ℝ 2 ν) :
    ‖f‖^2 = squareOn D f + squareOn Dᶜ f := by
  rw [l2_square]
  exact (integral_add_compl hD (Lp.memLp f).integrable_sq).symm

omit [IsFiniteMeasure ν] in
theorem sq_sub (D : Set X) (f v : Lp ℝ 2 ν) :
    squareOn D (f-v) ≤ 2*squareOn D f + 2*squareOn D v := by
  have hf := (Lp.memLp f).integrable_sq.restrict (s := D)
  have hv := (Lp.memLp v).integrable_sq.restrict (s := D)
  unfold squareOn
  rw [← integral_const_mul,← integral_const_mul,← integral_add (hf.const_mul _) (hv.const_mul _)]
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
    ((hf.const_mul _).add (hv.const_mul _))
  filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub f v)] with x hx
  change ((f-v) x)^2 ≤ 2*(f x)^2 + 2*(v x)^2
  rw [hx,Pi.sub_apply]
  linarith only [sq_nonneg (f x+v x)]

theorem coarse_norm (ν : Measure X) [IsFiniteMeasure ν] (hS : MeasurableSet S) (a z : ℝ) :
    ‖coarse ν hS a z‖^2 = ν.real S*a^2 + ν.real Sᶜ*z^2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [coarse,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    ind_pair,inter_self,inter_compl_self,compl_inter_self,measureReal_empty]
  ring

theorem coarse_bound (hS : MeasurableSet S) (a z : ℝ) (D : Set X) :
    squareOn D (coarse ν hS a z) ≤ ν.real D * (a^2+z^2) := by
  have hp : (ind ν hS : X → ℝ) =ᵐ[ν] S.indicator (fun _ => (1:ℝ)) := indicatorConstLp_coeFn
  have hm : (ind ν hS.compl : X → ℝ) =ᵐ[ν] Sᶜ.indicator (fun _ => (1:ℝ)) := indicatorConstLp_coeFn
  have h : (fun x => (coarse ν hS a z x)^2) ≤ᵐ[ν] (fun _ => a^2+z^2) := by
    filter_upwards [hp,hm,Lp.coeFn_smul a (ind ν hS),Lp.coeFn_smul z (ind ν hS.compl),
      Lp.coeFn_add (a • ind ν hS) (z • ind ν hS.compl)] with x hp hm ha hz he
    rw [coarse,he,Pi.add_apply,ha,hz,Pi.smul_apply,Pi.smul_apply,hp,hm]
    by_cases hx : x ∈ S <;> simp [hx, sq_nonneg]
  have hi := integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
    (integrable_const _) (ae_restrict_of_ae (s := D) h)
  rw [setIntegral_const,smul_eq_mul] at hi
  exact hi

theorem coarse_tail (hS : MeasurableSet S) (hm : 0 < ν.real S) (hn : 0 < ν.real Sᶜ)
    (a z : ℝ) {τ : ℝ} (hp : ν.real D ≤ τ) :
    squareOn D (coarse ν hS a z) ≤
      τ*(1/ν.real S+1/ν.real Sᶜ)*‖coarse ν hS a z‖^2 := by
  have hc : a^2+z^2 ≤ (1/ν.real S+1/ν.real Sᶜ)*‖coarse ν hS a z‖^2 := by
    rw [coarse_norm]
    have h₁ := mul_le_mul_of_nonneg_left
      (show ν.real S*a^2 ≤ ν.real S*a^2 + ν.real Sᶜ*z^2 from le_add_of_nonneg_right (by positivity))
      (show 0 ≤ 1/ν.real S by positivity)
    have h₂ := mul_le_mul_of_nonneg_left
      (show ν.real Sᶜ*z^2 ≤ ν.real S*a^2 + ν.real Sᶜ*z^2 from le_add_of_nonneg_left (by positivity))
      (show 0 ≤ 1/ν.real Sᶜ by positivity)
    rw [add_mul]
    refine (le_trans (le_of_eq ?_) (add_le_add h₁ h₂))
    field_simp
  rw [mul_assoc]
  exact (coarse_bound hS a z D).trans (mul_le_mul hp hc (by positivity)
    (measureReal_nonneg.trans hp))

end Lift
end Vision
end BridgeSpectrum

