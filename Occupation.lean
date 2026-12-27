import Plateau

/-! Sector probabilities and the endpoint density at the Maxwell window. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
open Pair.Rotating

variable {K : Kernel Pose} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {B : Noise μ}

theorem mass_sum (p : Parameters K) : p.data.m + p.data.n = 1 := by
  change p.law.real (sectorPlus p.angle) + p.law.real (sectorPlus p.angle)ᶜ = 1
  rw [measureReal_add_measureReal_compl (sector_measurable _),measureReal_def,measure_univ,ENNReal.toReal_one]

def normalization (p : Parameters K) :=
  p.T * √(2*π*p.T) * (K.normalizer p.T origin (target p.angle)).toReal / gaussian p.T p.angle

theorem exact_occupation (D : Disintegration K B) (p : Parameters K) (ht : p.T ≤ 1)
    (ha : |p.angle-π/2| ≤ 1/16) :
    p.data.m * normalization p = B.scaled p.T p.angle true ∧
    p.data.n * normalization p = B.scaled p.T p.angle false := by
  have H (b : Bool) : p.law.real (angularSet (sector p.angle b)) * normalization p =
      B.scaled p.T p.angle b := by
    have h := p.time
    have hp := ENNReal.toReal_pos (K.norm_pos p.time origin (target p.angle))
      (K.norm_finite p.time _ _)
    rw [Parameters.law,Kernel.real_mass _ p.time _ _ (angularSet_measurable (sector_borel _ _)),
      D _ p.time ht _ ha _ (sector_borel _ _) (fun x => sector_period _ x _),Noise.rescale,normalization]
    have hg : 0 < gaussian p.T p.angle := exp_pos _
    have hw : 0 < √(2*π*p.T) := by positivity
    rw [div_div,div_mul_div_comm,mul_comm (gaussian _ _),mul_assoc,
      mul_comm (gaussian _ _) (p.T*√(2*π*p.T)*_),mul_div_cancel_right₀ _ (by positivity)]
  constructor
  · have h := H true
    simp only [sector,if_true,angularSet_east] at h
    exact h
  · have h := H false
    simp only [sector,Bool.false_eq_true,if_false,show angularSet (east p.angle)ᶜ =
      (sectorPlus p.angle)ᶜ by rw [← angularSet_east]; rfl] at h
    exact h

variable [IsProbabilityMeasure μ] {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {p : ι → Parameters K} {ρ : ℝ}

theorem occupation (D : Disintegration K B)
    (ht : Tendsto (fun i => (p i).T) l (𝓝[>] 0))
    (hr : Tendsto (fun i => (p i).tilt) l (𝓝 ρ)) :
    Tendsto (fun i => normalization (p i)) l (𝓝 ((1+exp (-π*ρ))*Pair.prW)) ∧
    Tendsto (fun i => (p i).data.m) l (𝓝 (1/(1+exp (-π*ρ)))) ∧
    Tendsto (fun i => (p i).data.n) l (𝓝 (exp (-π*ρ)/(1+exp (-π*ρ)))) := by
  have h : ∀ᶠ i in l, (p i).data.m * normalization (p i) = B.scaled (p i).T (p i).angle true ∧
      (p i).data.n * normalization (p i) = B.scaled (p i).T (p i).angle false := by
    filter_upwards [(tendsto_nhdsWithin_iff.mp ht).1.eventually (gt_mem_nhds zero_lt_one),
      close_angle (angle_limit ht hr)] with i hi ha
    exact exact_occupation D (p i) (le_of_lt hi) ha
  have hm : Tendsto (fun i => (p i).data.m * normalization (p i)) l (𝓝 Pair.prW) :=
    (B.scaled_limit ht hr true).congr' (h.mono fun _ hi => hi.1.symm)
  have hn : Tendsto (fun i => (p i).data.n * normalization (p i)) l (𝓝 (exp (-π*ρ)*Pair.prW)) :=
    (B.scaled_limit ht hr false).congr' (h.mono fun _ hi => hi.2.symm)
  have hz := hm.add hn
  simp only [← add_mul,mass_sum,one_mul] at hz
  have hz' : Tendsto (fun i => normalization (p i)) l (𝓝 ((1+exp (-π*ρ))*Pair.prW)) := by
    rw [add_mul,one_mul]; exact hz
  have hp := Pair.prW_pos
  have hc : (1+exp (-π*ρ))*Pair.prW ≠ 0 := by positivity
  have he := hz'.eventually_ne hc
  have h₁ := hm.div hz' hc
  have h₂ := hn.div hz' hc
  rw [show Pair.prW/((1+exp (-π*ρ))*Pair.prW)=1/(1+exp (-π*ρ)) by field_simp; ring] at h₁
  rw [mul_div_mul_right _ _ hp.ne'] at h₂
  refine ⟨hz',h₁.congr' ?_,h₂.congr' ?_⟩ <;> filter_upwards [he] with i hi <;>
    exact mul_div_cancel_right₀ _ hi

end Lift
end Vision
end BridgeSpectrum

