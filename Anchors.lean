import Localization

/-! Explicit unweighted means as bounded functionals on the weighted graph domain. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
open Pair.Rotating

open Pair
open scoped RealInnerProductSpace

structure Anchor where
  region : Set Pose
  compact : IsCompact region
  positive : 0 < base.real region

namespace Anchor
variable (A : Anchor) {K : Kernel Pose} (p : Parameters K)
    (hvol : K.vol = (volume : Measure Pose).restrict fundamental) (hK : SmoothKernel K)

def mean (f : smooth) := (∫ z in A.region, f.val z ∂base) / base.real A.region
def weight (z : Pose) := A.region.indicator (fun y => (p.density y)⁻¹) z

include hK in
theorem mem_weight : MemLp (A.weight p) 2 p.law := by
  have hw : Continuous (fun y => (p.density y)⁻¹) :=
    (p.weight hK).C1.continuous.inv₀ (fun z => (p.density_pos z).ne')
  obtain ⟨C,hC⟩ := A.compact.exists_bound_of_continuousOn hw.continuousOn
  apply MemLp.of_bound (hw.measurable.indicator A.compact.measurableSet).aestronglyMeasurable (max C 0)
  refine Eventually.of_forall fun z => ?_
  by_cases hz : z ∈ A.region
  · rw [indicator_of_mem hz]; exact (hC z hz).trans (le_max_left _ _)
  · rw [indicator_of_not_mem hz,norm_zero]; exact le_max_right _ _

def functional : (closedFrame (p.regular hvol hK)).domain →L[ℝ] ℝ :=
  (base.real A.region)⁻¹ • ((innerSL ℝ ((A.mem_weight p hK).toLp _)).comp
    (closedFrame (p.regular hvol hK)).evaluation)

theorem functional_test (f : smooth) :
    A.functional p hvol hK ((closedFrame (p.regular hvol hK)).test f) = A.mean f := by
  let F := closedFrame (p.regular hvol hK)
  change (base.real A.region)⁻¹ * ⟪(A.mem_weight p hK).toLp _,F.evaluation (F.test f)⟫ = _
  have hf : (F.eval f : Pose → ℝ) =ᵐ[p.law] f.val := (mem_value (law_chart hvol p) f).coeFn_toLp
  rw [F.test_value,inner_repr (A.mem_weight p hK).coeFn_toLp hf,p.integrate hvol,
    mean,div_eq_inv_mul,← integral_indicator A.compact.measurableSet]
  congr 1
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  dsimp only
  by_cases hz : z ∈ A.region
  · rw [weight,indicator_of_mem hz,indicator_of_mem hz,← mul_assoc,
      mul_inv_cancel₀ (p.density_pos z).ne',one_mul]
  · rw [weight,indicator_of_not_mem hz,indicator_of_not_mem hz,zero_mul,mul_zero]

end Anchor

variable {K : Kernel Pose} {p : Parameters K}
    {hvol : K.vol = (volume : Measure Pose).restrict fundamental}

def dirichlet (p : Parameters K) (f : smooth) :=
  ∑ i : Fin 2, ∫ x, (fderiv ℝ f.val x (direction i x))^2 ∂p.law

theorem dirichlet_eq (R : Regular (law_chart hvol p)) (f : smooth) :
    dirichlet p f = ∑ i, ‖(closedFrame R).grad i f‖^2 := by
  rw [← Core.test_energy, smooth_energy]; rfl

theorem tail_constant (R : Regular (law_chart hvol p)) (D : Set Pose) (C : ℝ)
    (h : ∀ x : (closedFrame R).domain, squareOn D ((closedFrame R).evaluation x) ≤
      C*p.T*‖(closedFrame R).evaluation x‖^2 +
        C*√(‖(closedFrame R).evaluation x‖^2 * ∑ j, ‖(closedFrame R).derivative j x‖^2)) :
    p.law.real D ≤ C*p.T := by
  obtain ⟨u,hu,hz⟩ := constant_in_domain R
  have he : (ind p.law MeasurableSet.univ : Pose → ℝ) =ᵐ[p.law] fun _ => (1:ℝ) := by
    simpa [ind] using (indicatorConstLp_coeFn (μ := p.law) (p := 2)
      (hs := MeasurableSet.univ) (hμs := measure_ne_top p.law _) (c := (1:ℝ)))
  have hs (S : Set Pose) : squareOn S (ind p.law MeasurableSet.univ) = p.law.real S := by
    have hx : (fun z => (ind p.law MeasurableSet.univ z)^2) =ᵐ[p.law] (fun _ => (1:ℝ)) :=
      he.mono fun z h => by simp [h]
    rw [squareOn, integral_congr_ae (ae_restrict_of_ae hx),setIntegral_const,smul_eq_mul,mul_one]
  have hn : ‖ind p.law MeasurableSet.univ‖^2 = 1 := by
    rw [l2_square,← setIntegral_univ,← squareOn,hs,measureReal_def,measure_univ,ENNReal.toReal_one]
  simpa [hu,hz,hn,hs] using h u

end Lift
end Vision
end BridgeSpectrum

