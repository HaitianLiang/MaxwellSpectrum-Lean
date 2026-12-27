import MassTraverse

/-! Averaging a continuum of horizontal segments against a single product measure. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


open Metric

theorem segment_average {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {G : X → ℝ → ℝ≥0∞} (hm : Measurable (Function.uncurry G))
    {D A B : ℝ≥0∞}
    (h : ∀ᵐ z ∂μ, D ≤ 3 * (G z 0 + G z 1 + ∫⁻ s in Set.Icc (0:ℝ) 1, G z s))
    (hu : ∀ s ∈ Set.Icc (0:ℝ) 1, A * (∫⁻ z, G z s ∂μ) ≤ B) :
    A * (D * μ Set.univ) ≤ 9 * B := by
  have hh (s) : Measurable (fun z => G z s) := joint_apply hm measurable_id measurable_const
  have hv := lintegral_mono_ae (f := fun _ => D) h
  have h₀ : volume (Set.Icc (0:ℝ) 1) = 1 := by simp
  rw [lintegral_const,lintegral_const_mul' _ _ (by norm_num),
    lintegral_add_left ((hh 0).add (hh 1)),lintegral_add_left (hh 0),
    lintegral_lintegral_swap hm.aemeasurable] at hv
  have hl : A * (∫⁻ s in Set.Icc (0:ℝ) 1, ∫⁻ z, G z s ∂μ) ≤ B := by
    have he : Measurable (fun s => ∫⁻ z, G z s ∂μ) := hm.lintegral_prod_left'
    rw [← lintegral_const_mul _ he]
    refine (setLIntegral_mono' measurableSet_Icc (g := fun _ => B) hu).trans (le_of_eq ?_)
    simp [h₀]
  refine (mul_le_mul_left' hv A).trans ?_
  rw [mul_left_comm,mul_add A,mul_add A]
  refine (mul_le_mul_left' (add_le_add (add_le_add (hu 0 ⟨le_rfl,zero_le_one⟩)
    (hu 1 ⟨zero_le_one,le_rfl⟩)) hl) 3).trans (le_of_eq ?_)
  ring

def patchLaw (n : ℕ) (t r : ℝ) :=
  ((angleLaw n t).restrict (ball 0 r)).prod ((volume : Measure (Space n)).restrict (ball 0 t))

theorem patch_total (n : ℕ) (t r : ℝ) :
    patchLaw n t r Set.univ = angleLaw n t (ball 0 r) * volume (ball (0:Space n) t) := by
  rw [patchLaw,← Set.univ_prod_univ,Measure.prod_prod]
  simp

theorem patch_in (n : ℕ) (t r : ℝ) :
    ∀ᵐ z ∂patchLaw n t r, z.1 ∈ ball 0 r := by
  exact (Measure.quasiMeasurePreserving_fst (μ := (angleLaw n t).restrict (ball 0 r))
    (ν := (volume : Measure (Space n)).restrict (ball 0 t))).ae (ae_restrict_mem measurableSet_ball)

theorem patch_route (i j : Fin n) (s t r : ℝ) {g : Full n → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ z, g (quotientPoint (passage i j z.1 z.2 s)) ∂patchLaw n t r) =
    ∫⁻ x in ball 0 r, patchIntegral t g (x+route i j s) ∂angleLaw n t := by
  have h : Measurable (fun z : Cover n => g (quotientPoint (passage i j z.1 z.2 s))) :=
    hg.comp ((project_meas.comp (measurable_fst.add_const (route i j s))).prodMk measurable_snd)
  rw [patchLaw,lintegral_prod _ h.aemeasurable]
  rfl

end Roots
end MaxwellNetwork
