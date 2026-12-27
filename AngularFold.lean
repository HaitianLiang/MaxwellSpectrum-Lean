import InteriorPI

/-! Energy control on a compact set crossing the seam of the angular chart. -/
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

open Metric

theorem flat_period (f : smooth) (x : Pose) : flat f (translate x) = flat f x := by
  have he : fderiv ℝ f.val (translate x) = fderiv ℝ f.val x := by
    have ht : translate = fun z => z + ((0,0,π) : Pose) := by ext <;> simp [translate]
    have hid : f.val ∘ translate = f.val := funext f.property.2.1
    have hb : DifferentiableAt ℝ translate x := by rw [ht]; fun_prop
    have hz := fderiv_comp x ((test_C1 f).differentiable le_rfl (translate x)) hb
    rw [hid] at hz
    have ht' : fderiv ℝ translate x = ContinuousLinearMap.id ℝ Pose := by
      rw [ht,fderiv_add_const]; exact fderiv_id
    rw [ht',ContinuousLinearMap.comp_id] at hz
    exact hz.symm
  simp only [flat,differentiate,he,(turn x).1,(turn x).2,map_neg,neg_sq]

def window := {x : Pose | -π ≤ x.2.2 ∧ x.2.2 < 2*π}

theorem period_three {S : Set Pose} (hs : IsCompact S) (hu : S ⊆ window)
    {F : Pose → ℝ} (nf : ∀ x, 0 ≤ F x) (pf : ∀ x, F (translate x) = F x)
    (hf : Continuous F) (hi : Integrable F base) :
    (∫ x in S, F x) ≤ 3 * ∫ x, F x ∂base := by
  let G := fundamental.indicator F
  let u : Pose := (0,0,π)
  have hg : Integrable G := (show IntegrableOn F fundamental volume from hi).integrable_indicator fundamental_measurable
  have hm (a : Pose) : Integrable (fun x => G (x+a)) :=
    ((translate_full a).integrable_comp hg.aestronglyMeasurable).mpr hg
  have he (a : Pose) : (∫ x, G (x+a)) = ∫ x, F x ∂base := by
    have h := integral_map (translate_full a).measurable.aemeasurable
      (show AEStronglyMeasurable G (volume.map (fun x => x+a)) by
        rw [(translate_full a).map_eq]; exact hg.aestronglyMeasurable)
    rw [(translate_full a).map_eq] at h
    exact h.symm.trans (integral_indicator fundamental_measurable)
  have hn (x : Pose) : 0 ≤ G x := indicator_nonneg (fun y _ => nf y) _
  have hj : (∫ x in S, F x) ≤ ∫ x, G (x+u) + G x + G (x+ -u) := by
    refine le_trans (setIntegral_mono_on (hf.continuousOn.integrableOn_compact hs)
      (((hm u).add hg |>.add (hm (-u))).integrableOn) hs.measurableSet ?_)
      (setIntegral_le_integral ((hm u).add hg |>.add (hm (-u)))
        (Eventually.of_forall fun x => add_nonneg (add_nonneg (hn _) (hn _)) (hn _)))
    intro x hx
    obtain ⟨hl,hr⟩ := hu hx
    change F x ≤ G (x+u) + G x + G (x+ -u)
    have ha (y : Pose) : y+u = translate y := by ext <;> simp [u,translate]
    by_cases h : x.2.2 < 0
    · have hh : x+u ∈ fundamental := by
        change x.2.2+π ∈ Ico 0 π
        constructor <;> linarith
      have h₁ : G (x+u) = F x := (indicator_of_mem hh F).trans (by rw [ha,pf])
      linarith only [h₁,hn x,hn (x+ -u)]
    by_cases h' : x.2.2 < π
    · have h₁ : G x = F x := indicator_of_mem (show x ∈ fundamental from ⟨le_of_not_gt h,h'⟩) _
      linarith only [h₁,hn (x+u),hn (x+ -u)]
    have hh : x+ -u ∈ fundamental := by
      change x.2.2+ -π ∈ Ico 0 π
      constructor <;> linarith
    have h₁ : G (x+ -u) = F x := (indicator_of_mem hh F).trans (by
      rw [← pf (x+ -u),← ha,neg_add_cancel_right])
    linarith only [h₁,hn (x+u),hn x]
  have hij : Integrable (fun x => G (x+u)+G x) := (hm u).add hg
  rw [integral_add hij (hm (-u)),integral_add (hm u) hg,he,he,
    show (∫ x, G x) = ∫ x, F x ∂base from integral_indicator fundamental_measurable] at hj
  linarith only [hj]

variable {K : Kernel Pose} (p : Parameters K) (hK : SmoothKernel K)
    (hvol : K.vol = (volume : Measure Pose).restrict fundamental)

theorem energy_pos_weak (f : smooth) : 0 ≤ dirichlet p f :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

include hvol hK in
theorem folded_energy {S : Set Pose} (hs : IsCompact S) (hu : S ⊆ window) (f : smooth) :
    (∫ x in S, p.density x * flat f x) ≤ 3 * dirichlet p f := by
  let F := fun x => p.density x * flat f x
  have hc : Continuous F := (p.weight hK).C1.continuous.mul (flat_cont f)
  have hi : Integrable F base := by
    obtain ⟨R,hR⟩ := f.property.2.2
    have h : Spatial f.val R := ⟨test_C1 f,hR⟩
    apply base_integrable hc (R := R)
    intro x hx
    simp [F,flat,differentiate,h.outside_deriv hx]
  have hp (x : Pose) : F (translate x) = F x := by
    simp only [F,(p.weight hK).period x,flat_period]
  have hn (x : Pose) : 0 ≤ F x := mul_nonneg (p.density_pos _).le (flat_nn _ _)
  have h := period_three hs hu hn hp hc hi
  have he : (∫ x, F x ∂base) = ∫ x, flat f x ∂p.law := (p.integrate hvol _).symm
  have hint (i : Fin 2) : Integrable (fun x => (differentiate i f.val x)^2) p.law :=
    (mem_action (law_chart hvol p) i f).integrable_sq
  rw [he,show (∫ x, flat f x ∂p.law) = dirichlet p f from by
    rw [dirichlet,Fin.sum_univ_two]; exact integral_add (hint 0) (hint 1)] at h
  exact h

end Trial
end Lift
end Vision
end BridgeSpectrum
