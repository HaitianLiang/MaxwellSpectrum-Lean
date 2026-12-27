import ItoGenerator
import UniformProfile
import Bracket

/-! The generator on the original smooth periodic core, with all derivative bounds discharged. -/
noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal
namespace BridgeSpectrum
namespace Vision
namespace Lift
namespace Sew
namespace SpatialIto

open Pair.Rotating Regularity
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem outside {R : ℝ} {g : Pose → E} (hg : ∀ x, R < radius x → g x = 0)
    (z : Pose) (hz : R < radius z) : fderiv ℝ g z = 0 := by
  have hc : Continuous radius := by unfold radius; fun_prop
  have h : g =ᶠ[𝓝 z] fun _ => (0:E) :=
    ((hc.tendsto z).eventually (lt_mem_nhds hz)).mono fun y hy => hg y hy
  rw [h.fderiv_eq,fderiv_const_apply]

omit [NormedSpace ℝ E] in
theorem uniform_bound {R : ℝ} {g : Pose → E} (hc : Continuous g)
    (hp : ∀ n z, g (shifted n z) = g z) (hg : ∀ x, R < radius x → g x = 0) :
    ∃ L : ℝ, ∀ z, ‖g z‖ ≤ L := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:Pose) (max R π)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max C 0,fun z => ?_⟩
  by_cases hb : R < radius z
  · rw [hg z hb,norm_zero]; exact le_max_right _ _
  obtain ⟨n,hn⟩ := shift_exists z
  rw [← hp n z]
  apply le_trans (hC _ _) (le_max_left _ _)
  rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,Prod.norm_def]
  have h := max_le_iff.mp (le_of_not_gt hb : max ‖z.1‖ ‖z.2.1‖ ≤ R)
  exact max_le (h.1.trans (le_max_left _ _))
    (max_le (h.2.trans (le_max_left _ _)) (hn.trans (le_max_right _ _)))

theorem smooth_jet (f : smooth) : ∃ L, ∀ z, Jet f.val z L := by
  obtain ⟨R,hR⟩ := f.property.2.2
  have hc : ContDiff ℝ 2 f.val := f.property.1.of_le (WithTop.coe_le_coe.mpr (le_top : (2:ENat) ≤ ⊤))
  have h (n : ℤ) (z : Pose) : f.val (shifted n z) = f.val z := by
    have hp : Function.Periodic (fun x => f.val (z.1,z.2.1,x)) π := fun x =>
      f.property.2.1 (z.1,z.2.1,x)
    simpa only [zsmul_eq_mul] using hp.zsmul n z.2.2
  have h₁ (n : ℤ) := shift_deriv (d₁ hc) (h n)
  have h₂ (n : ℤ) := shift_deriv (d₂ hc) (h₁ n)
  obtain ⟨a,ha⟩ := uniform_bound hc.continuous h hR
  obtain ⟨b,hb⟩ := uniform_bound (d₂ hc).continuous h₁ (outside hR)
  obtain ⟨c,hc'⟩ := uniform_bound (hess_cont hc) h₂ (outside (outside hR))
  exact ⟨max a (max b c),fun z => ⟨hc,(ha z).trans (le_max_left _ _),
    (hb z).trans ((le_max_left _ _).trans (le_max_right _ _)),
    (hc' z).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩

theorem straight (i : Fin 2) (z : Pose) : fderiv ℝ (direction i) z (direction i z) = 0 := by
  let p := fun r : ℝ => z + r • direction i z
  have h : HasDerivAt p (direction i z) 0 := by
    simpa [p] using (((hasDerivAt_id' (0:ℝ)).smul_const (direction i z)).const_add z)
  have he := (((Radial.c_direction i).differentiable (by norm_num) (p 0)).hasFDerivAt.comp_hasDerivAt 0 h)
  have hc : direction i ∘ p = fun _ => direction i z := by
    funext r
    fin_cases i <;> simp [Function.comp,p,direction]
  rw [hc,show p 0 = z by simp [p]] at he
  exact he.unique (hasDerivAt_const _ _)

theorem sum_squares {f : Pose → ℝ} (hf : ContDiff ℝ 2 f) (z : Pose) :
    generator f z = (differentiate 0 (differentiate 0 f) z +
      differentiate 1 (differentiate 1 f) z) / 2 := by
  have h (i : Fin 2) : differentiate i (differentiate i f) z =
      fderiv ℝ f z (fderiv ℝ (direction i) z (direction i z)) +
        Hess f z (direction i z) (direction i z) := by
    unfold differentiate
    rw [fderiv_clm_apply (d₂ hf z) ((Radial.c_direction i).differentiable (by norm_num) z)]
    rfl
  simp only [h,straight,map_zero,zero_add,generator]

theorem core_generator (f : smooth) (z : Pose) :
    Tendsto (fun t => ((∫ w, f.val (endpoint WienerTree.standard t z w)
        ∂WienerTree.probability.prod WienerTree.probability) - f.val z) / t)
      (𝓝[>] 0) (𝓝 ((differentiate 0 (differentiate 0 f.val) z +
        differentiate 1 (differentiate 1 f.val) z) / 2)) := by
  obtain ⟨L,hL⟩ := smooth_jet f
  rw [← sum_squares (hL z).smooth]
  exact ito_generator _ hL f.property.2.1 z

end SpatialIto
end Sew
end Lift
end Vision
end BridgeSpectrum
