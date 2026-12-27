import LogDerivatives

/-! Absolute integrability of all four curvature and energy terms for the explicit flow. -/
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

open Radial

theorem obs_cont {k : Pose → ℝ} (hk : ContDiff ℝ 2 k) (hp : ∀ z, 0 < k z)
    {g : Derivatives → ℝ} (hg : g ∈ observables) :
    Continuous (fun z => k z * g (logData k z)) := by
  let f := fun y => log (k y)
  have hf : ContDiff ℝ 2 f := hk.log fun y => (hp y).ne'
  have h₁ : Continuous (fderiv ℝ f) := (hf.fderiv_right (m := 1) (by norm_num)).continuous
  have h₂ : Continuous (fderiv ℝ (fderiv ℝ f)) :=
    ((hf.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuous
  have hx := (c_direction 0).continuous
  have hv := (c_direction 1).continuous
  have hy : Continuous Y := by unfold Y; fun_prop
  have a := h₁.clm_apply hx
  have b := h₁.clm_apply hv
  have c := h₁.clm_apply hy
  have d := (h₂.clm_apply hx).clm_apply hx
  have e := (h₂.clm_apply hx).clm_apply hv
  have i := (h₂.clm_apply hv).clm_apply hv
  have j := (h₂.clm_apply hy).clm_apply hv
  have l := (h₂.clm_apply hx).clm_apply hy
  refine hk.continuous.mul ?_
  simp only [observables,mem_insert_iff,mem_singleton_iff] at hg
  rcases hg with rfl|rfl|rfl|rfl
  · exact (a.pow 2).add (b.pow 2)
  · exact (a.pow 2).add (c.pow 2)
  · exact ((((((d.pow 2).add (e.pow 2)).add ((e.add c).pow 2)).add (i.pow 2)).add
      ((continuous_const.mul a).mul j)).sub (a.pow 2)).sub ((continuous_const.mul b).mul l)
  · exact (((d.pow 2).add (l.pow 2)).add (e.pow 2)).add (j.pow 2)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (B : PinnedGaussian μ) {t u : ℝ}

theorem bounded_observables (hB : BridgeLaw B) (ht : 0 < t) (a : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ g ∈ observables, ∀ z : Pose, |z.2.2| ≤ π →
      ‖profile B t a z * g (logData (profile B t a) z)‖ ≤ M := by
  obtain ⟨L,hL,h⟩ := gain_four B hB ht a
  refine ⟨48*L,by positivity,fun g hg z hz => ?_⟩
  have hp := positive_profile B hB ht a
  have hh := obs_bound (data_bound (twice_of_bridge B hB t ht a) hp z) hg
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (hp z)]
  refine (mul_le_mul_of_nonneg_left hh (hp z).le).trans ?_
  linarith only [h z hz]

theorem flow_probability (hu : 0 ≤ u) (z : Pose) : IsProbabilityMeasure (flow B z u) := by
  by_cases h : u = 0
  · simp only [flow,if_pos h]; infer_instance
  have hp := lt_of_le_of_ne hu (Ne.symm h)
  constructor
  rw [flow,if_neg h,withDensity_apply _ MeasurableSet.univ,
    setLIntegral_univ,transition_unit B (by positivity)]

theorem flow_int (hB : BridgeLaw B) (t d : ℝ) (z : Pose) {u : ℝ}
    (hu : 0 ≤ u) (ht : 0 < t-2*u) {g : Derivatives → ℝ} (hg : g ∈ observables) :
    Integrable (integrand B t d u g) (flow B z u) := by
  haveI := flow_probability B hu z
  have hc : Continuous (integrand B t d u g) :=
    obs_cont (twice_of_bridge B hB _ ht d) (positive_profile B hB ht d) hg
  by_cases he : u = 0
  · rw [flow,if_pos he]
    exact integrable_dirac
  obtain ⟨M,_,h⟩ := bounded_observables B hB ht d
  refine (integrable_const M).mono' hc.aestronglyMeasurable ?_
  have hchart : ∀ᵐ y ∂flow B z u, ‖y.2.2‖ ≤ π := by
    rw [flow,if_neg he]
    exact (withDensity_absolutelyContinuous _ _).ae_le chart_volume
  filter_upwards [hchart] with y hy
  exact h g hg y hy

theorem flow_int_all (hB : BridgeLaw B) (t d : ℝ) (z : Pose) :
    ∀ u ∈ Ioo 0 (t/4), ∀ g ∈ ({gamma,extra,iter,iterExtra} : Set (Derivatives → ℝ)),
      Integrable (integrand B t d u g) (flow B z u) :=
  fun _ hu _ hg => flow_int B hB t d z hu.1.le (by linarith [hu.1,hu.2]) hg

end Regularity
end Sew
end Lift
end Vision
end BridgeSpectrum
