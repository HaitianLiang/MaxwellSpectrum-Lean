import GateLayer

/-! From vanishing relative layer mass to the L² trial estimate. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
open Pair.Rotating

open Pair
variable {K : Kernel Pose}

def layer := angularSet strip
def scaleError (p : Parameters K) := √(p.law.real layer / Pair.variance p.data.m p.data.n)

theorem layer_measurable : MeasurableSet layer :=
  angularSet_measurable strip_closed.measurableSet

def Plateau (p : Parameters K) (u : Lp ℝ 2 p.law) : Prop :=
  ∀ᵐ z ∂p.law, (0 ≤ u z ∧ u z ≤ 1) ∧
    (z ∉ layer → u z = (sectorPlus p.angle)ᶜ.indicator (fun _ => (1:ℝ)) z)

theorem plateau_error (p : Parameters K) (u : Lp ℝ 2 p.law) (h : Plateau p u) :
    ‖u - ind p.law (sector_measurable p.angle).compl‖^2 ≤
      scaleError p ^ 2 * Pair.variance p.data.m p.data.n := by
  let S := (sectorPlus p.angle)ᶜ
  let v := ind p.law (sector_measurable p.angle).compl
  have he : (v : Pose → ℝ) =ᵐ[p.law] S.indicator (fun _ => (1:ℝ)) := indicatorConstLp_coeFn
  have hu : (fun z => ((u-v) z)^2) ≤ᵐ[p.law] layer.indicator (fun _ => (1:ℝ)) := by
    filter_upwards [h,he,Lp.coeFn_sub u v] with z hz hv hsub
    change ((u-v) z)^2 ≤ layer.indicator (fun _ => (1:ℝ)) z
    rw [hsub,Pi.sub_apply,hv]
    by_cases hL : z ∈ layer
    · rw [indicator_of_mem hL]
      obtain ⟨⟨h₁,h₂⟩,_⟩ := hz
      by_cases hs : z ∈ S
      · rw [indicator_of_mem hs]; nlinarith
      · rw [indicator_of_not_mem hs]; nlinarith
    · rw [indicator_of_not_mem hL,show u z = S.indicator (fun _ => (1:ℝ)) z from hz.2 hL]
      norm_num
  have hi := integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
    ((integrable_const (1:ℝ)).indicator layer_measurable) hu
  rw [integral_indicator layer_measurable,setIntegral_const,smul_eq_mul,mul_one] at hi
  have hV : 0 < Pair.variance p.data.m p.data.n := by
    have := p.data.m0; have := p.data.n0
    unfold Pair.variance; positivity
  rw [l2_square,scaleError,Real.sq_sqrt (div_nonneg measureReal_nonneg hV.le),
    div_mul_cancel₀ _ hV.ne']
  exact hi

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {B : Noise μ}

theorem exact_layer (D : Disintegration K B) (p : Parameters K) (ht : p.T ≤ 1)
    (ha : |p.angle-π/2| ≤ 1/16) (b : Bool) :
    p.law.real layer / (if b then p.data.m else p.data.n) =
      B.raw p.T p.angle strip / B.raw p.T p.angle (sector p.angle b) := by
  have hu : p.law.real layer = p.data.Z * √(π*p.T/2) * B.raw p.T p.angle strip := by
    rw [Parameters.law,Kernel.real_mass _ p.time _ _ layer_measurable,layer,
      D _ p.time ht _ ha strip strip_closed.measurableSet strip_period]
    exact scale_identity p.time _ _ (ENNReal.toReal_pos (K.norm_pos p.time _ _) (K.norm_finite p.time _ _))
  have hs : (if b then p.data.m else p.data.n) =
      p.law.real (angularSet (sector p.angle b)) := by
    cases b
    · change p.law.real (sectorPlus p.angle)ᶜ = p.law.real (angularSet (east p.angle)ᶜ)
      rw [← angularSet_east]; rfl
    · change p.law.real (sectorPlus p.angle) = p.law.real (angularSet (east p.angle))
      rw [angularSet_east]
  rw [hu,hs,exact_sector D p ht ha]
  have := p.data.z0
  have := p.time
  exact mul_div_mul_left _ _ (by positivity : p.data.Z * √(π*p.T/2) ≠ 0)

theorem error_limit [IsProbabilityMeasure μ] {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (D : Disintegration K B) (p : ι → Parameters K) {ρ : ℝ}
    (ht : Tendsto (fun i => (p i).T) l (𝓝[>] 0))
    (hr : Tendsto (fun i => (p i).tilt) l (𝓝 ρ)) :
    Tendsto (fun i => scaleError (p i)) l (𝓝 0) := by
  have h (b : Bool) : Tendsto (fun i => (p i).law.real layer /
      (if b then (p i).data.m else (p i).data.n)) l (𝓝 0) := by
    apply (B.strip_ratio ht hr b).congr'
    filter_upwards [(tendsto_nhdsWithin_iff.mp ht).1.eventually (gt_mem_nhds zero_lt_one),
      close_angle (angle_limit ht hr)] with i hi ha
    exact (exact_layer D (p i) (le_of_lt hi) ha b).symm
  have hh := ((h true).add (h false)).sqrt
  simp only [Bool.false_eq_true,if_false,if_true,zero_add,Real.sqrt_zero] at hh
  refine hh.congr' (Eventually.of_forall fun i => ?_)
  unfold scaleError Pair.variance
  congr 1
  have := (p i).data.m0; have := (p i).data.n0
  field_simp; ring

end Lift
end Vision
end BridgeSpectrum

