import StripLimit

/-! Represent the local two-anchor error as an integral of nonnegative costs on the vertical lines. -/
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

open Radial Metric
variable {K : Kernel Pose} (p : Parameters K) (f : smooth) (u v : ℝ)
    (hK : SmoothKernel K)

def targetMean (z : Pose) :=
  (sectorPlus p.angle).indicator (fun _ => u) z + (sectorPlus p.angle)ᶜ.indicator (fun _ => v) z

def residualSq (z : Pose) :=
  outsideᶜ.indicator (fun z => (f.val z - targetMean p u v z)^2) z

def slabCost (z : Pose) := p.density z * residualSq p f u v z

def alongCost (q : Point) := ∫ x in Ico 0 π, slabCost p f u v (pose q x)

theorem slab_nn (z : Pose) : 0 ≤ slabCost p f u v z :=
  mul_nonneg (p.density_pos _).le (indicator_nonneg (fun _ _ => sq_nonneg _) z)

theorem cost_square (hvol : K.vol = (volume : Measure Pose).restrict fundamental)
    (k : SmoothKernel K) :
    (∫ z, slabCost p f u v z ∂base) =
    squareOn outsideᶜ ((frame hvol k p).eval f -
      coarse p.law (sector_measurable p.angle) u v) := by
  have hs := sector_measurable p.angle
  let S := sectorPlus p.angle
  let F := frame hvol k p
  have hp : (ind p.law hs : Pose → ℝ) =ᵐ[p.law] S.indicator (fun _ => (1:ℝ)) := indicatorConstLp_coeFn
  have hm : (ind p.law hs.compl : Pose → ℝ) =ᵐ[p.law] Sᶜ.indicator (fun _ => (1:ℝ)) :=
    indicatorConstLp_coeFn
  have hv : (F.eval f : Pose → ℝ) =ᵐ[p.law] f.val := (mem_value (law_chart hvol p) f).coeFn_toLp
  unfold slabCost
  rw [← p.integrate hvol]
  unfold residualSq
  rw [integral_indicator borel.compl]
  unfold squareOn
  apply integral_congr_ae
  apply ae_restrict_of_ae
  filter_upwards [hp,hm,hv,Lp.coeFn_smul u (ind p.law hs),Lp.coeFn_smul v (ind p.law hs.compl),
    Lp.coeFn_add (u • ind p.law hs) (v • ind p.law hs.compl),Lp.coeFn_sub (F.eval f)
      (coarse p.law hs u v)] with z hp hm hf hu hv he hsub
  change (f.val z-targetMean p u v z)^2 = ((F.eval f-coarse p.law hs u v) z)^2
  rw [hsub,Pi.sub_apply,coarse,he,Pi.add_apply,hu,hv,Pi.smul_apply,Pi.smul_apply,hp,hm,hf]
  unfold S at *
  by_cases hz : z ∈ sectorPlus p.angle <;> simp [targetMean,hz]

include hK

theorem slab_meas : Measurable (slabCost p f u v) := by
  have hm : Measurable (targetMean p u v) :=
    (measurable_const.indicator (sector_measurable p.angle)).add
      (measurable_const.indicator (sector_measurable p.angle).compl)
  exact (p.weight hK).C1.continuous.measurable.mul
    ((((test_C1 f).continuous.measurable.sub hm).pow_const 2).indicator borel.compl)

theorem slab_int : Integrable (slabCost p f u v) base := by
  let S := closedBall (0:Pose) (1+π)
  have hs : IsCompact S := isCompact_closedBall _ _
  let g := fun z : Pose => p.density z*((f.val z-u)^2+(f.val z-v)^2)
  have hg : Continuous g :=
    (p.weight hK).C1.continuous.mul ((((test_C1 f).continuous.sub continuous_const).pow 2).add
      (((test_C1 f).continuous.sub continuous_const).pow 2))
  have h := ((hg.continuousOn.integrableOn_compact (μ := (volume : Measure Pose)) hs).integrable_indicator
    hs.measurableSet).mono_measure (Measure.restrict_le_self (s := fundamental))
  refine h.mono' (slab_meas p f u v hK).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := (volume : Measure Pose)) fundamental_measurable] with z hz
  rw [Real.norm_of_nonneg (slab_nn _ _ _ _ _)]
  by_cases hx : z ∈ outsideᶜ
  · have hh : z ∈ S := by
      have hl : size z < 2 := lt_of_not_ge hx
      unfold size at hl
      have ha : ‖z.1‖ ≤ 1 := by rw [Real.norm_eq_abs,abs_le]; constructor <;> nlinarith [sq_nonneg z.2.1]
      have hb : ‖z.2.1‖ ≤ 1 := by rw [Real.norm_eq_abs,abs_le]; constructor <;> nlinarith [sq_nonneg z.1]
      have hc : ‖z.2.2‖ ≤ π := by rw [Real.norm_eq_abs,abs_of_nonneg hz.1]; exact hz.2.le
      rw [show S = closedBall (0:Pose) (1+π) from rfl,mem_closedBall,dist_zero_right,
        Prod.norm_def,Prod.norm_def,max_le_iff,max_le_iff]
      exact ⟨by linarith [pi_pos],by linarith [pi_pos],by linarith⟩
    rw [indicator_of_mem hh,slabCost,residualSq,indicator_of_mem hx]
    apply mul_le_mul_of_nonneg_left _ (p.density_pos z).le
    by_cases h' : z ∈ sectorPlus p.angle <;> simp [targetMean,h',sq_nonneg]
  · rw [slabCost,residualSq,indicator_of_not_mem hx,mul_zero]
    exact indicator_nonneg (fun y _ => mul_nonneg (p.density_pos y).le (add_nonneg
      (sq_nonneg _) (sq_nonneg _))) z

theorem slab_plane : Integrable (alongCost p f u v) ∧
    (∫ q, alongCost p f u v q) = ∫ z, slabCost p f u v z ∂base ∧
    ∀ᵐ q : Point, IntegrableOn (fun x => slabCost p f u v (pose q x)) (Ico 0 π) := by
  let ν := (volume : Measure ℝ).restrict (Ico 0 π)
  let e := MeasurableEquiv.prodAssoc (α := ℝ) (β := ℝ) (γ := ℝ)
  have h : MeasurePreserving e ((volume : Measure Point).prod ν) base := by
    rw [base_prod]; exact measurePreserving_prodAssoc _ _ _
  have hi := (h.integrable_comp (slab_meas p f u v hK).aestronglyMeasurable).mpr
    (slab_int p f u v hK)
  refine ⟨hi.integral_prod_left,?_,hi.prod_right_ae⟩
  rw [← h.integral_comp' (slabCost p f u v)]
  exact (integral_prod _ hi).symm

end Trial
end Lift
end Vision
end BridgeSpectrum
