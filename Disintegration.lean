import AngularMass
import GaussianMoment

/-! Transfer the angular mass limits to the midpoint law via a finite-time disintegration. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
open Pair.Rotating

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K : Kernel Pose}

def angularSet (S : Set ℝ) : Set Pose := {z | z.2.2 ∈ S}

theorem angularSet_measurable {S : Set ℝ} (h : MeasurableSet S) : MeasurableSet (angularSet S) :=
  h.preimage (measurable_snd.comp measurable_snd)

theorem angularSet_east (d : ℝ) : angularSet (east d) = sectorPlus d := by
  ext z
  simp [angularSet,east,sectorPlus,target]

/-- The precise finite-time stochastic input. It is stated without limits, for every
periodic Borel event, using the original product of two time-T/2 densities. -/
def Disintegration (K : Kernel Pose) (B : Noise μ) : Prop :=
  ∀ T : ℝ, 0 < T → T ≤ 1 → ∀ d : ℝ, |d-π/2| ≤ 1/16 →
    ∀ S : Set ℝ, MeasurableSet S → (∀ x : ℝ, x+π ∈ S ↔ x ∈ S) →
    (∫⁻ z in angularSet S, K.weight T origin (target d) z ∂K.vol).toReal =
      B.raw T d S / (T*√(2*π*T))

theorem scale_identity {T : ℝ} (ht : 0 < T) (A p : ℝ) (hp : 0 < p) :
    A / (T*√(2*π*T)) / p = 1 / (π*T^2*p) * √(π*T/2) * A := by
  have hs : √(π*T/2) * √(2*π*T) = π*T := by
    rw [← Real.sqrt_mul (by positivity), show π*T/2*(2*π*T) = (π*T)^2 by ring,
      Real.sqrt_sq (by positivity)]
  rw [div_div,div_mul_eq_mul_div,div_mul_eq_mul_div,
    div_eq_div_iff (by positivity) (by positivity)]
  linear_combination A * T * p * hs.symm

variable {B : Noise μ}

omit [IsProbabilityMeasure μ] in
theorem exact_sector (D : Disintegration K B) (p : Parameters K) (ht : p.T ≤ 1)
    (ha : |p.angle-π/2| ≤ 1/16) (b : Bool) :
    p.law.real (angularSet (sector p.angle b)) =
      p.data.Z * √(π*p.T/2) * B.raw p.T p.angle (sector p.angle b) := by
  have hs := sector_borel p.angle b
  rw [Parameters.law,Kernel.real_mass _ p.time _ _ (angularSet_measurable hs),
    D _ p.time ht _ ha _ hs (fun x => sector_period p.angle x b)]
  exact scale_identity p.time _ _ (ENNReal.toReal_pos (K.norm_pos p.time _ _) (K.norm_finite p.time _ _))

omit [IsProbabilityMeasure μ] in
theorem exact_ratio (D : Disintegration K B) (p : Parameters K) (ht : p.T ≤ 1)
    (ha : |p.angle-π/2| ≤ 1/16) (b : Bool) :
    (if b then p.data.m/p.data.plus else p.data.n/p.data.minus) =
    B.raw p.T p.angle (sector p.angle b) / (well (chosen p.angle b)*gaussian p.T (chosen p.angle b)) := by
  have he := exact_sector D p ht ha b
  have H : p.law.real (angularSet (sector p.angle b)) /
      (p.data.Z * √(π*p.T/2) * well (chosen p.angle b) * gaussian p.T (chosen p.angle b)) =
      B.raw p.T p.angle (sector p.angle b) / (well (chosen p.angle b)*gaussian p.T (chosen p.angle b)) := by
    have h₀ := p.data.z0
    have h₁ := p.time
    rw [he,mul_assoc _ (well _),mul_div_mul_left _ _ (by positivity : p.data.Z * √(π*p.T/2) ≠ 0)]
  refine Eq.trans ?_ H
  cases b
  · change p.data.n / p.data.minus = p.law.real (angularSet (east p.angle)ᶜ) /
      (p.data.Z * √(π*p.T/2) * well (p.angle-π) * gaussian p.T (p.angle-π))
    rw [show angularSet (east p.angle)ᶜ = (sectorPlus p.angle)ᶜ by rw [← angularSet_east]; rfl,
      show p.angle-π = -(π/2+p.T*p.tilt) by unfold Parameters.angle; ring,gaussian,neg_sq]
    rfl
  · change p.data.m / p.data.plus = p.law.real (angularSet (east p.angle)) /
      (p.data.Z * √(π*p.T/2) * well p.angle * gaussian p.T p.angle)
    rw [angularSet_east]
    rfl

theorem both_masses {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (D : Disintegration K B) (p : ι → Parameters K) {ρ : ℝ}
    (ht : Tendsto (fun i => (p i).T) l (𝓝[>] 0))
    (hr : Tendsto (fun i => (p i).tilt) l (𝓝 ρ)) :
    Tendsto (fun i => (p i).data.m/(p i).data.plus) l (𝓝 1) ∧
    Tendsto (fun i => (p i).data.n/(p i).data.minus) l (𝓝 1) := by
  have hc (b : Bool) : Tendsto (fun i => if b then (p i).data.m/(p i).data.plus else
      (p i).data.n/(p i).data.minus) l (𝓝 1) := by
    apply (B.relative_mass ht hr b).congr'
    filter_upwards [(tendsto_nhdsWithin_iff.mp ht).1.eventually (gt_mem_nhds zero_lt_one),
      close_angle (angle_limit ht hr)] with i hi ha
    exact (exact_ratio D (p i) (le_of_lt hi) ha b).symm
  exact ⟨hc true,hc false⟩

end Lift
end Vision
end BridgeSpectrum

