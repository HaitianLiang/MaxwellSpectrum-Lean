import PulseEuler

/-! Exponential changes of variables for paired translations on a common probability space. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] {μ : Measure Ω} {ν : Measure Ξ}

def arcExp (x : ℝ) := ENNReal.ofReal (exp x)
theorem arcExp_add (a b : ℝ) : arcExp (a+b) = arcExp a * arcExp b := by
  rw [arcExp,exp_add,ENNReal.ofReal_mul (exp_pos _).le]; rfl

structure ArcMove (μ : Measure Ω) where
  step : ℝ → Ω → Ω
  bias : ℝ → Ω → ℝ
  fee : ℝ
  step_meas : ∀ s, Measurable (step s)
  bias_meas : ∀ s, Measurable (bias s)
  pair : ∀ s x, bias s x + bias (-s) x = -fee * s^2
  change : ∀ s (G : Ω → ℝ≥0∞), Measurable G →
    (∫⁻ x, arcExp (bias s x) * G (step s x) ∂μ) = ∫⁻ x, G x ∂μ

theorem ArcMove.weight (A : ArcMove μ) (s : ℝ) :
    Measurable (fun x => arcExp (A.bias s x)) := (A.bias_meas s).exp.ennreal_ofReal

theorem ArcMove.full (A : ArcMove μ) (s : ℝ) {p : Ω → Prop}
    (h : ∀ᵐ x ∂μ, p x) : ∀ᵐ x ∂μ, p (A.step s x) := by
  let W := fun x => arcExp (A.bias s x)
  have hm : MeasurePreserving (A.step s) (μ.withDensity W) μ := by
    refine ⟨A.step_meas s,?_⟩
    ext S hS
    rw [Measure.map_apply (A.step_meas s) hS]
    have he := A.change s (S.indicator (fun _ => 1)) (measurable_const.indicator hS)
    rw [withDensity_apply _ ((A.step_meas s) hS),← lintegral_indicator ((A.step_meas s) hS)]
    rw [lintegral_indicator hS,lintegral_const,Measure.restrict_apply_univ,one_mul] at he
    refine Eq.trans ?_ he
    refine lintegral_congr fun x => ?_
    by_cases hx : A.step s x ∈ S
    · rw [Set.indicator_of_mem (show x ∈ A.step s ⁻¹' S from hx),Set.indicator_of_mem hx,mul_one]
    rw [Set.indicator_of_not_mem (show x ∉ A.step s ⁻¹' S from hx),Set.indicator_of_not_mem hx,mul_zero]
  have h' := (ae_withDensity_iff (A.weight s)).mp (hm.quasiMeasurePreserving.ae h)
  exact h'.mono fun x hx => hx (ENNReal.ofReal_pos.mpr (exp_pos _)).ne'

def arcStatic (μ : Measure Ω) : ArcMove μ where
  step _ := id
  bias _ _ := 0
  fee := 0
  step_meas _ := measurable_id
  bias_meas _ := measurable_const
  pair _ _ := by simp
  change _ _ _ := by simp [arcExp]

def ArcMove.prod [SFinite ν] (A : ArcMove μ) (B : ArcMove ν) : ArcMove (μ.prod ν) where
  step s z := (A.step s z.1,B.step s z.2)
  bias s z := A.bias s z.1 + B.bias s z.2
  fee := A.fee + B.fee
  step_meas s := ((A.step_meas s).comp measurable_fst).prodMk ((B.step_meas s).comp measurable_snd)
  bias_meas s := ((A.bias_meas s).comp measurable_fst).add ((B.bias_meas s).comp measurable_snd)
  pair s z := by linarith [A.pair s z.1,B.pair s z.2]
  change s G hG := by
    simp_rw [arcExp_add,mul_assoc]
    have hm : Measurable (fun z : Ω × Ξ => arcExp (A.bias s z.1) *
        (arcExp (B.bias s z.2) * G (A.step s z.1,B.step s z.2))) :=
      ((A.weight s).comp measurable_fst).mul (((B.weight s).comp measurable_snd).mul
        (hG.comp (((A.step_meas s).comp measurable_fst).prodMk ((B.step_meas s).comp measurable_snd))))
    rw [lintegral_prod _ hm.aemeasurable,lintegral_prod _ hG.aemeasurable,
      ← A.change s _ hG.lintegral_prod_right']
    refine lintegral_congr fun x => ?_
    rw [lintegral_const_mul' _ _ (show arcExp (A.bias s x) ≠ ⊤ from ENNReal.ofReal_ne_top)]
    exact congrArg (_ * ·) (B.change s (fun y => G (A.step s x,y))
      (hG.comp (measurable_const.prodMk measurable_id)))

def ArcMove.push (A : ArcMove μ) (f : Ω → Ξ) (g : Ξ → Ω) (hf : MeasurePreserving f μ ν)
    (hg : Measurable g) (hi : Function.LeftInverse g f) : ArcMove ν where
  step s y := f (A.step s (g y))
  bias s y := A.bias s (g y)
  fee := A.fee
  step_meas s := hf.measurable.comp ((A.step_meas s).comp hg)
  bias_meas s := (A.bias_meas s).comp hg
  pair s y := A.pair s (g y)
  change s G hG := by
    have hm := ((A.weight s).comp hg).mul
      ((hG.comp hf.measurable).comp ((A.step_meas s).comp hg))
    simp only [Function.comp_def] at hm
    rw [← hf.lintegral_comp hm,← hf.lintegral_comp hG]
    simpa only [Function.comp_def,hi _] using A.change s (G ∘ f) (hG.comp hf.measurable)

end Roots
end MaxwellNetwork
