import DiffEvents

/-! Conditioning by projected shrinking balls at every specified endpoint. No exchange with a small-time limit is made. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


open Metric Regularity

theorem pinning (m : Measure (State n)) [IsProbabilityMeasure m] (hn : 3 ≤ n)
    {t : ℝ} (ht : 0 < t) (b : Cover n) (hb : ∑ i, b.1 i = 0)
    {S : Set (State n)} (hS : MeasurableSet S) :
    Tendsto (fun r => (experiment m hn t).real (S ×ˢ tube b r) /
      (terminal m hn t).real (tube b r)) (𝓝[>] 0)
      (𝓝 ((posterior m hn t (quotientPoint b)).real S)) := by
  let ν := terminal m hn t
  haveI := posterior_probability m hn ht
  let g := fun z => (posterior m hn t z).real S
  have hm : Measurable g :=
    ((Measure.measurable_coe hS).comp (posterior m hn t).measurable).ennreal_toReal
  have hi : Integrable g ν := by
    refine (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    exact (Real.norm_of_nonneg measureReal_nonneg).trans_le measureReal_le_one
  have hc : ContinuousAt (fun z => g (quotientPoint z)) b :=
    (ENNReal.continuousAt_toReal (measure_ne_top (posterior m hn t (quotientPoint b)) S)).tendsto.comp
      ((posterior_continuous m hn ht hS).tendsto b)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff_ball.mp
    (hc.tendsto.eventually (Metric.ball_mem_nhds _ (half_pos hε)))
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds hδ)] with r hr hr'
  have hp : 0 < ν.real (tube b r) := tube_pos m hn ht b hb hr
  have ha (x) (hx : x ∈ tube b r) : |g x - g (quotientPoint b)| < ε/2 := by
    obtain ⟨z,hz,rfl⟩ := hx
    rw [← Real.dist_eq]
    exact h z ((mem_ball.mp hz).trans hr')
  have hlo := setIntegral_mono_on (μ := ν) (f := fun _ => g (quotientPoint b) - ε/2) (g := g)
    (integrable_const _) hi.integrableOn (s := tube b r) (tube_meas hn _ _)
    (fun x hx => by linarith [(abs_lt.mp (ha x hx)).1])
  have hhi := setIntegral_mono_on (μ := ν) (f := g) (g := fun _ => g (quotientPoint b) + ε/2)
    hi.integrableOn (integrable_const _) (s := tube b r) (tube_meas hn _ _)
    (fun x hx => by linarith [(abs_lt.mp (ha x hx)).2])
  rw [setIntegral_const,smul_eq_mul,mul_comm] at hlo hhi
  rw [Real.dist_eq,event_identity m hn ht hS (tube_meas hn _ _)]
  change |(∫ x in tube b r, g x ∂ν) / ν.real (tube b r) - g (quotientPoint b)| < ε
  exact abs_lt.mpr ⟨by linarith [(le_div_iff₀ hp).mpr hlo],
    by linarith [(div_le_iff₀ hp).mpr hhi]⟩

def startPoint (n : ℕ) : State n :=
  ⟨quotientPoint (0,0),show ∑ i, (0 : Coord n) i = 0 by simp⟩

def prior (hn : 3 ≤ n) (T : ℝ) := walk hn (T/2) (startPoint n)
instance prior_prob (hn : 3 ≤ n) (T : ℝ) : IsProbabilityMeasure (prior hn T) :=
  IsMarkovKernel.isProbabilityMeasure _

def midBridge (hn : 3 ≤ n) (T : ℝ) (b : Cover n) :=
  posterior (prior hn T) hn (T/2) (quotientPoint b)

theorem midpoint_probability (hn : 3 ≤ n) {T : ℝ} (ht : 0 < T) (b : Cover n) :
    IsProbabilityMeasure (midBridge hn T b) :=
  (posterior_probability (prior hn T) hn (half_pos ht)).isProbabilityMeasure _

theorem maxwell_pinning (hn : 3 ≤ n) {T : ℝ} (ht : 0 < T) (i : Fin n)
    (d : Coord n) (hd : ∑ j, d j = 0) {S : Set (State n)} (hS : MeasurableSet S) :
    Tendsto (fun r => (experiment (prior hn T) hn (T/2)).real (S ×ˢ tube (ray i+d,0) r) /
      (terminal (prior hn T) hn (T/2)).real (tube (ray i+d,0) r)) (𝓝[>] 0)
      (𝓝 ((midBridge hn T (ray i+d,0)).real S)) := by
  apply pinning _ _ (half_pos ht) _ _ hS
  simp [sum_add_distrib,ray_sum,hd]

end Roots
end MaxwellNetwork
