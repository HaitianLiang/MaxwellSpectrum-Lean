import CriticalWindow

/-! A differential criterion for the tail estimate in the two horizontal directions. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
open Pair.Rotating

open Pair
open scoped RealInnerProductSpace

variable {K : Kernel Pose} {p : Parameters K} {D : Set Pose} {C : ℝ}

/-- The fluxes already include the density. Only the vertical flux requires
matching at the two boundaries of the angular cell. -/
structure Flux (p : Parameters K) (D : Set Pose) (C : ℝ) where
  J : Fin 2 → Pose → ℝ
  C1 : ∀ i, ContDiff ℝ 1 (J i)
  periodic : ∀ x, J 1 (translate x) = J 1 x
  bound : ∀ i x, |J i x| ≤ (C/4)*p.density x
  divergence : ∀ x, differentiate 0 (J 0) x + differentiate 1 (J 1) x +
    D.indicator (fun _ => (1:ℝ)) x * p.density x ≤ C*p.T*p.density x

namespace Flux
variable (A : Flux p D C)

def product (f : smooth) (i : Fin 2) (x : Pose) := A.J i x * (f.val x * f.val x)
def fluxDeriv (f : smooth) (i : Fin 2) (x : Pose) :=
  differentiate i (A.product f i) x / p.density x
def multiplier (f : smooth) (i : Fin 2) (x : Pose) := (2 * A.J i x / p.density x) * f.val x
def mixed (f : smooth) (i : Fin 2) (x : Pose) := A.multiplier f i x * action i f x

theorem product_spatial (f : smooth) (i : Fin 2) : ∃ R, Spatial (A.product f i) R := by
  obtain ⟨R,hR⟩ := f.property.2.2
  refine ⟨R,(A.C1 i).mul ((test_C1 f).mul (test_C1 f)),?_⟩
  intro x hx; simp [product,hR x hx]

theorem zero_integral (hvol : K.vol = (volume : Measure Pose).restrict fundamental)
    (f : smooth) (i : Fin 2) : (∫ x, A.fluxDeriv f i x ∂p.law) = 0 := by
  obtain ⟨R,hR⟩ := A.product_spatial f i
  have hz : (∫ x, differentiate i (A.product f i) x ∂base) = 0 := by
    fin_cases i
    · exact hR.horizontal_zero
    · apply hR.t_zero
      intro x
      change A.J 1 (translate x)*(f.val (translate x)*f.val (translate x)) =
        A.J 1 x*(f.val x*f.val x)
      rw [A.periodic,f.property.2.1]
  rw [p.integrate hvol]
  refine Eq.trans (integral_congr_ae ?_) hz
  exact Eventually.of_forall fun x => mul_div_cancel₀ _ (p.density_pos x).ne'

theorem deriv_int (hvol : K.vol = (volume : Measure Pose).restrict fundamental)
    (hK : SmoothKernel K) (f : smooth) (i : Fin 2) : Integrable (A.fluxDeriv f i) p.law := by
  obtain ⟨R,hR⟩ := A.product_spatial f i
  have hc : Continuous (A.fluxDeriv f i) := (continuous_diff hR.C1 i).div
    (p.weight hK).C1.continuous (fun x => (p.density_pos x).ne')
  apply (mem_chart (law_chart hvol p) hc R ?_).integrable (by norm_num)
  intro x hx
  rw [fluxDeriv,differentiate,hR.outside_deriv hx,ContinuousLinearMap.zero_apply,zero_div]

theorem pointwise (f : smooth) (x : Pose) :
    D.indicator (fun z => f.val z ^ 2) x ≤ C*p.T*f.val x^2 +
      A.mixed f 0 x + A.mixed f 1 x - A.fluxDeriv f 0 x - A.fluxDeriv f 1 x := by
  have hh (i : Fin 2) :
      (A.mixed f i x - A.fluxDeriv f i x)*p.density x = -differentiate i (A.J i) x * f.val x^2 := by
    unfold mixed multiplier fluxDeriv product
    rw [differentiate_mul (A.C1 i) ((test_C1 f).mul (test_C1 f)),
      differentiate_mul (test_C1 f) (test_C1 f)]
    rw [show action i f x = differentiate i f.val x from rfl]
    have hp := p.density_pos x
    field_simp
    ring
  have hi : D.indicator (fun z => f.val z^2) x =
      D.indicator (fun _ => (1:ℝ)) x * f.val x^2 := by
    by_cases hx : x ∈ D <;> simp [hx]
  rw [hi]
  apply le_of_mul_le_mul_right _ (p.density_pos x)
  linarith only [hh 0,hh 1,mul_le_mul_of_nonneg_right (A.divergence x) (sq_nonneg (f.val x))]

theorem multiplier_bound (f : smooth) (i : Fin 2) (x : Pose) :
    ‖A.multiplier f i x‖ ≤ C/2*‖f.val x‖ := by
  rw [multiplier,norm_mul,Real.norm_eq_abs,abs_div,abs_of_pos (p.density_pos x),abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [div_le_iff₀ (p.density_pos x)]
  linarith only [A.bound i x]

theorem multiplier_mem (hvol : K.vol = (volume : Measure Pose).restrict fundamental)
    (hK : SmoothKernel K) (f : smooth) (i : Fin 2) : MemLp (A.multiplier f i) 2 p.law := by
  have hc : Continuous (A.multiplier f i) :=
    (((continuous_const.mul (A.C1 i).continuous).div (p.weight hK).C1.continuous
      (fun x => (p.density_pos x).ne'))).mul (test_C1 f).continuous
  exact ((mem_value (law_chart hvol p) f).norm.const_mul (C/2)).mono' hc.aestronglyMeasurable
    (Eventually.of_forall (A.multiplier_bound f i))

theorem mixed_int (hvol : K.vol = (volume : Measure Pose).restrict fundamental)
    (hK : SmoothKernel K) (f : smooth) (i : Fin 2) : Integrable (A.mixed f i) p.law :=
  (A.multiplier_mem hvol hK f i).integrable_mul (mem_action (law_chart hvol p) i f)

theorem mixed_bound (hvol : K.vol = (volume : Measure Pose).restrict fundamental)
    (hK : SmoothKernel K) (hc : 0 ≤ C) (f : smooth) (i : Fin 2) :
    (∫ x, A.mixed f i x ∂p.law) ≤ C/2 * ‖(frame hvol hK p).eval f‖ * √(dirichlet p f) := by
  let F := frame hvol hK p
  let u := (A.multiplier_mem hvol hK f i).toLp _
  have hu : (u : Pose → ℝ) =ᵐ[p.law] A.multiplier f i := (A.multiplier_mem hvol hK f i).coeFn_toLp
  have hv : (F.eval f : Pose → ℝ) =ᵐ[p.law] f.val := (mem_value (law_chart hvol p) f).coeFn_toLp
  have hg : (F.grad i f : Pose → ℝ) =ᵐ[p.law] action i f := (mem_action (law_chart hvol p) i f).coeFn_toLp
  have hn : ‖u‖ ≤ C/2*‖F.eval f‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hu,hv] with x hx hy
    rw [hx,hy]
    exact A.multiplier_bound f i x
  have hs : ‖F.grad i f‖ ≤ √(dirichlet p f) := by
    rw [dirichlet_eq (hvol := hvol) (p.regular hvol hK)]
    refine (Real.sqrt_sq (norm_nonneg (F.grad i f))).symm.le.trans (Real.sqrt_le_sqrt ?_)
    exact Finset.single_le_sum (f := fun j => ‖F.grad j f‖^2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)
  unfold mixed
  rw [← inner_repr hu hg]
  exact ((le_abs_self _).trans (abs_real_inner_le_norm u (F.grad i f))).trans
    (mul_le_mul hn hs (norm_nonneg _) (by positivity))

end Flux

end Lift
end Vision
end BridgeSpectrum

