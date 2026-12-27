import RawDensity

/-! Small-time probabilities for the explicit product using only the pinned one-time marginals. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
open Pair.Rotating

namespace Sew
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  (B : PinnedGaussian μ) [IsProbabilityMeasure μ]
  {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {T r : ι → ℝ} {ρ : ℝ}

theorem scaled_sector_limit (ht : Tendsto T l (𝓝[>] 0)) (hr : Tendsto r l (𝓝 ρ)) (b : Bool) :
    Tendsto (fun i =>
      let d := π/2-T i*r i
      massScale (T i) d * (paired B (T i) d).real (angularSet (sector d b)))
      l (𝓝 (principal ρ b)) := by
  apply ((joined B).noise.scaled_limit ht hr b).congr'
  obtain ⟨h0,hp⟩ := tendsto_nhdsWithin_iff.mp ht
  filter_upwards [hp,h0.eventually (gt_mem_nhds zero_lt_one),close_angle (angle_limit ht hr)]
    with i hi hi' ha
  exact (scaled_event B hi (le_of_lt hi') ha b).symm

omit [IsProbabilityMeasure μ] in
theorem scaled_add {T d : ℝ}
    (hp : massScale T d * (paired B T d).real (sectorPlus d) ≠ 0)
    (hm : massScale T d * (paired B T d).real (sectorPlus d)ᶜ ≠ 0) :
    massScale T d * (paired B T d).real (sectorPlus d) +
      massScale T d * (paired B T d).real (sectorPlus d)ᶜ =
      massScale T d * (paired B T d).real univ := by
  have hf := (ENNReal.toReal_ne_zero.mp (mul_ne_zero_iff.mp hp).2).2
  have hg := (ENNReal.toReal_ne_zero.mp (mul_ne_zero_iff.mp hm).2).2
  rw [← mul_add,measureReal_def,measureReal_def,← ENNReal.toReal_add hf hg,
    measure_add_measure_compl (sector_measurable _),measureReal_def]

/-- No kernel, finite-mass hypothesis, differentiability, gate or spectral estimate.
The statement is universal over the declared class of pinned path laws. -/
theorem raw_limits (ht : Tendsto T l (𝓝[>] 0)) (hr : Tendsto r l (𝓝 ρ)) :
    let d := fun i => π/2-T i*r i
    (∀ᶠ i in l, IsProbabilityMeasure (law B (T i) (d i))) ∧
    Tendsto (fun i => massScale (T i) (d i) * (paired B (T i) (d i)).real univ)
      l (𝓝 ((1+exp (-π*ρ))*Pair.prW)) ∧
    Tendsto (fun i => (law B (T i) (d i)).real (sectorPlus (d i)))
      l (𝓝 (1/(1+exp (-π*ρ)))) ∧
    Tendsto (fun i => (law B (T i) (d i)).real (sectorPlus (d i))ᶜ)
      l (𝓝 (exp (-π*ρ)/(1+exp (-π*ρ)))) := by
  let d := fun i => π/2-T i*r i
  have hp := scaled_sector_limit B ht hr true
  have hm := scaled_sector_limit B ht hr false
  simp only [sector,if_true,angularSet_east,principal] at hp
  have he (a : ℝ) : angularSet (east a)ᶜ = (sectorPlus a)ᶜ := by
    rw [← angularSet_east]; rfl
  simp only [sector,Bool.false_eq_true,if_false,he,principal] at hm
  have hw := Pair.prW_pos
  have hz : Tendsto (fun i => massScale (T i) (d i) * (paired B (T i) (d i)).real univ)
      l (𝓝 ((1+exp (-π*ρ))*Pair.prW)) := by
    rw [add_mul,one_mul]
    apply (hp.add hm).congr'
    filter_upwards [hp.eventually_ne hw.ne',hm.eventually_ne (by positivity)] with i hi hi'
    exact scaled_add B hi hi'
  have hc : (1+exp (-π*ρ))*Pair.prW ≠ 0 := by positivity
  have h₁ := hp.div hz hc
  have h₂ := hm.div hz hc
  rw [show Pair.prW/((1+exp (-π*ρ))*Pair.prW)=1/(1+exp (-π*ρ)) by field_simp; ring] at h₁
  rw [mul_div_mul_right _ _ hw.ne'] at h₂
  refine ⟨(hz.eventually_ne hc).mono (fun _ hi => normalized B hi),hz,h₁.congr' ?_,h₂.congr' ?_⟩ <;>
    filter_upwards [(tendsto_nhdsWithin_iff.mp ht).2] with i hi <;>
    exact (scaled_law B hi _ _).symm

end Sew

end Lift
end Vision
end BridgeSpectrum

