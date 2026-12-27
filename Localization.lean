import TailSplit
import Occupation

/-! Absorbing the tail cost into a small L² error and the compact chain estimate. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
open Pair.Rotating

open Pair
variable {K : Kernel Pose}

def leak (C : ℝ) (p : Parameters K) := C*p.T*(1/p.data.m+1/p.data.n)
def driftError (C : ℝ) (p : Parameters K) := √(4*(C+1)*p.T+8*leak C p)

theorem tail_young {T N E C b : ℝ} (ht : 0 < T) (hn : 0 ≤ N)
    (he : 0 ≤ E) (hsize : 2*C^2 ≤ b*T) :
    C*T*N+C*√(N*E) ≤ (C+1)*T*N+(b/8)*E := by
  apply le_of_mul_le_mul_left _ ht
  rw [Real.sqrt_mul hn]
  have h := sq_nonneg (2*T*√N-C*√E)
  rw [sub_sq,mul_pow,mul_pow,mul_pow,Real.sq_sqrt hn,Real.sq_sqrt he] at h
  linarith only [h,mul_le_mul_of_nonneg_right hsize he]

theorem absorb {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {D : Set X} (hD : MeasurableSet D) (f v : Lp ℝ 2 ν) {b E τ η : ℝ}
    (hb : 0 ≤ b) (he : 0 ≤ E) (ht : 0 ≤ τ) (hl : 0 ≤ η) (hη : η ≤ 1/8)
    (hi : squareOn D (f-v) ≤ (b/4)*E)
    (ho : squareOn Dᶜ f ≤ τ*‖f‖^2+(b/8)*E)
    (hv : squareOn Dᶜ v ≤ η*‖v‖^2) :
    ‖f-v‖ ≤ √(4*τ+8*η)*‖f‖ + √(b*E) := by
  have h₁ : ‖v‖ ≤ ‖f‖+‖f-v‖ := by
    simpa using norm_sub_le f (f-v)
  have h₂ : ‖v‖^2 ≤ 2*‖f‖^2+2*‖f-v‖^2 := by
    linarith only [pow_le_pow_left₀ (norm_nonneg _) h₁ 2,sq_nonneg (‖f‖-‖f-v‖)]
  have hs : ‖f-v‖^2 ≤ (4*τ+8*η)*‖f‖^2 + b*E := by
    linarith only [sq_split hD (f-v),sq_sub Dᶜ f v,hi,ho,hv,
      mul_le_mul_of_nonneg_left h₂ hl,mul_le_mul_of_nonneg_right hη (sq_nonneg ‖f-v‖)]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [add_sq,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  exact hs.trans (add_le_add (le_add_of_nonneg_right (by positivity)) le_rfl)

theorem global_from_cylinder (p : Parameters K) {C b E a z : ℝ} (f : Lp ℝ 2 p.law)
    {D : Set Pose} (hD : MeasurableSet D)
    (hc : 0 ≤ C) (hb : 0 ≤ b) (he : 0 ≤ E) (hsize : 2*C^2 ≤ b*p.T)
    (hη : leak C p ≤ 1/8) (hm : p.law.real Dᶜ ≤ C*p.T)
    (hi : squareOn D (f - coarse p.law (sector_measurable p.angle) a z) ≤ (b/4)*E)
    (ho : squareOn Dᶜ f ≤ C*p.T*‖f‖^2 + C*√(‖f‖^2*E)) :
    ‖f - coarse p.law (sector_measurable p.angle) a z‖ ≤ driftError C p * ‖f‖ + √(b*E) := by
  have ht := p.time; have := p.data.m0; have := p.data.n0
  unfold driftError
  rw [mul_assoc (4:ℝ)]
  exact absorb hD f _ hb he (by positivity) (by unfold leak; positivity) hη hi
    (ho.trans (tail_young ht (sq_nonneg _) he hsize))
    (coarse_tail (sector_measurable p.angle) p.plus p.minus _ _ hm)

variable {ι : Type*} {l : Filter ι} {p : ι → Parameters K}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {B : Noise μ} {ρ C s : ℝ}

theorem exponential_budget (hs : 0 < s)
    (ht : Tendsto (fun i => (p i).T) l (𝓝[>] 0)) (C : ℝ) :
    ∀ᶠ i in l, 2*C^2 ≤ exp (s/(p i).T)*(p i).T := by
  have hv := (tendsto_nhdsWithin_iff.mp ht).1.const_mul (2*C^2)
  rw [mul_zero] at hv
  filter_upwards [hv.eventually (gt_mem_nhds (by positivity : 0 < s^2/2))] with i hi
  have ht' := (p i).time
  have h : (s/(p i).T)^2/2 ≤ exp (s/(p i).T) := by
    have hn : 0 ≤ s/(p i).T := by positivity
    linarith [Real.quadratic_le_exp_of_nonneg hn]
  have hh := mul_le_mul_of_nonneg_right h (sq_nonneg (p i).T)
  rw [show (s/(p i).T)^2/2*(p i).T^2 = s^2/2 by field_simp; ring] at hh
  apply le_of_mul_le_mul_right _ ht'
  linarith only [hh,show 2*C^2*(p i).T < s^2/2 from hi]

theorem drift_limit [l.IsCountablyGenerated] (D : Disintegration K B)
    (ht : Tendsto (fun i => (p i).T) l (𝓝[>] 0))
    (hr : Tendsto (fun i => (p i).tilt) l (𝓝 ρ)) (C : ℝ) :
    Tendsto (fun i => leak C (p i)) l (𝓝 0) ∧
    Tendsto (fun i => driftError C (p i)) l (𝓝 0) := by
  obtain ⟨_,hm,hn⟩ := occupation D ht hr
  have hi := (tendsto_const_nhds (x := (1:ℝ))).div hm (by positivity)
  have hj := (tendsto_const_nhds (x := (1:ℝ))).div hn (by positivity)
  have ht' := (tendsto_nhdsWithin_iff.mp ht).1
  have h : Tendsto (fun i => leak C (p i)) l (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using (ht'.const_mul C).mul (hi.add hj)
  refine ⟨h,?_⟩
  simpa only [driftError,mul_zero,add_zero,Real.sqrt_zero] using
    ((ht'.const_mul (4*(C+1))).add (h.const_mul 8)).sqrt

end Lift
end Vision
end BridgeSpectrum

