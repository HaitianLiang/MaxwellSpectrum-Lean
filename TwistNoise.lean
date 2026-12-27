import TangentPairs

/-! Centred rotation coefficients, with zero mean for each positive duration. -/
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

open ProbabilityTheory

theorem std_neg : stdLaw.map (fun x => -x) = stdLaw := by
  have h := gaussianReal_map_const_mul (μ := 0) (v := 1) (-1)
  norm_num at h
  exact h

theorem pair_neg : pairLaw.map (fun w => -w) = pairLaw := by
  unfold pairLaw
  change (stdLaw.prod stdLaw).map (Prod.map (fun x => -x) (fun x => -x)) = _
  rw [← Measure.map_prod_map _ _ measurable_neg measurable_neg,std_neg]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (A : Wiener μ)
    {h : ℝ}

def sineW (h : ℝ) (w : Ω × Point) := sin (sigma h*A.W w.1 1)/sigma h
def angleW (h : ℝ) (w : Ω × Point) := cos (sigma h*A.W w.1 1)*sineW A h w

theorem sine_bound (hh : 0 < h) (w : Ω × Point) :
    |sineW A h w| ≤ envelope A w ∧ |angleW A h w| ≤ envelope A w := by
  have ha : |A.W w.1 1| ≤ envelope A w := (le_max_right _ _).trans (le_max_right _ _)
  have he : |sineW A h w| ≤ envelope A w := by
    rw [sineW,abs_div,abs_of_pos (sigma_pos hh),div_le_iff₀ (sigma_pos hh)]
    refine Real.abs_sin_le_abs.trans ?_
    rw [abs_mul,abs_of_pos (sigma_pos hh),mul_comm]
    exact mul_le_mul_of_nonneg_right ha (sigma_pos hh).le
  rw [angleW,abs_mul]
  exact ⟨he,(mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans he⟩

theorem sine_limit (w : Ω × Point) :
    Tendsto (fun h => sineW A h w) (𝓝[>] 0) (𝓝 (A.W w.1 1)) ∧
    Tendsto (fun h => angleW A h w) (𝓝[>] 0) (𝓝 (A.W w.1 1)) := by
  have hσ : Tendsto sigma (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨sigma_limit,by filter_upwards [self_mem_nhdsWithin] with h hh using sigma_pos hh⟩
  have h₁ := (((hasDerivAt_id' (0:ℝ)).mul_const (A.W w.1 1)).sin.tendsto_slope_zero_right).comp hσ
  have h₂ : Tendsto (fun h => sineW A h w) (𝓝[>] 0) (𝓝 (A.W w.1 1)) := by
    simpa [Function.comp_def,sineW,div_eq_inv_mul] using h₁
  exact ⟨h₂,by simpa [angleW,Function.comp_def] using (((continuous_cos.tendsto _).comp (sigma_limit.mul_const (A.W w.1 1))).mul h₂)⟩

theorem hor_zero (t : ℝ) (w : Ω × Point) :
    (speed A t 0 w).1 = (hor A t w).1 ∧ (speed A t 0 w).2.1 = (hor A t w).2 := by
  simp [speed,pose,spin]

theorem hor_meas (t : ℝ) : Measurable (hor A t) := by
  have he : hor A t = fun w => ((speed A t 0 w).1,(speed A t 0 w).2.1) :=
    funext fun w => Prod.ext (hor_zero A t w).1.symm (hor_zero A t w).2.symm
  rw [he]
  exact (speed_meas A _ _).fst.prodMk (speed_meas A _ _).snd.fst

theorem hor_bound (hh : 0 < h) :
    ∀ᵐ w ∂sampleLaw μ, |(hor A (2*h) w).1| ≤ envelope A w ∧
      |(hor A (2*h) w).2| ≤ envelope A w := by
  filter_upwards [speed_le A (mul_pos two_pos hh) 0] with w hw
  rw [Prod.norm_def,Prod.norm_def,(hor_zero A _ w).1,(hor_zero A _ w).2] at hw
  exact ⟨(max_le_iff.mp hw).1,(max_le_iff.mp (max_le_iff.mp hw).2).1⟩

theorem hor_limit (w : Ω × Point) :
    Tendsto (fun h => hor A (2*h) w) (𝓝[>] 0) (𝓝 (w.2.1,0)) := by
  have he := (speed_cont A 0 w).tendsto.comp to_zero
  have hx := ((show Continuous (fun p : Pose => (p.1,p.2.1)) by fun_prop).tendsto _).comp he
  simp only [Function.comp_def,(hor_zero A _ w).1,(hor_zero A _ w).2,Prod.mk.eta] at hx
  have e : hor A 0 w = (w.2.1,0) := by simp [hor,gram_zero,tri,Sym.det]
  rw [e] at hx
  exact hx

variable [IsProbabilityMeasure μ]

theorem planar_odd {f : Ω × Point → ℝ} (hm : Measurable f)
    (he : ∀ ω w, f (ω,-w) = -f (ω,w)) : (∫ w, f w ∂sampleLaw μ) = 0 := by
  have h : MeasurePreserving (fun w : Ω × Point => (w.1,-w.2)) (sampleLaw μ) (sampleLaw μ) := by
    refine ⟨by fun_prop,?_⟩
    change (μ.prod pairLaw).map (Prod.map id (fun w => -w)) = μ.prod pairLaw
    rw [← Measure.map_prod_map _ _ measurable_id measurable_neg,pair_neg,Measure.map_id]
  have hf := integral_map (μ := sampleLaw μ) h.measurable.aemeasurable hm.aestronglyMeasurable
  rw [h.map_eq] at hf
  simp only [he,integral_neg] at hf
  linarith

theorem angle_mean (hh : 0 < h) : Integrable (angleW A h) (sampleLaw μ) ∧
    (∫ w, angleW A h w ∂sampleLaw μ) = 0 := by
  let g := fun x => cos (sigma h*x)*(sin (sigma h*x)/sigma h)
  have hg : Measurable g := by unfold g; fun_prop
  have hm : Measurable (angleW A h) := hg.comp ((terminal_meas A).comp measurable_fst)
  have hi : Integrable (angleW A h) (sampleLaw μ) :=
    (show Integrable (envelope A) (sampleLaw μ) by simpa using envelope_moment A 1).mono'
      hm.aestronglyMeasurable (Eventually.of_forall fun w => (sine_bound A hh w).2)
  have hl : (sampleLaw μ).map (fun w => A.W w.1 1) = stdLaw := by
    rw [show (fun w : Ω × Point => A.W w.1 1) = (fun ω => A.W ω 1) ∘ Prod.fst from rfl,
      ← Measure.map_map (terminal_meas A) measurable_fst]; simp [sampleLaw,terminal_law]
  refine ⟨hi,?_⟩
  have hm' : Measurable (fun w : Ω × Point => A.W w.1 1) := (terminal_meas A).comp measurable_fst
  change (∫ w, g (A.W w.1 1) ∂sampleLaw μ) = 0
  rw [← integral_map hm'.aemeasurable hg.aestronglyMeasurable,hl]
  have he := integral_map (μ := stdLaw) measurable_neg.aemeasurable hg.aestronglyMeasurable
  rw [std_neg] at he
  have hn (x) : g (-x) = -g x := by simp [g]; ring
  simp only [hn,integral_neg] at he
  linarith

end Regularity
end Sew
end Lift
end Vision
end BridgeSpectrum
