import ExponentialMass
import ExponentialTrial

/-! The upper half of the logarithmic Maxwell rate, without score, gate, spectral or asymptotic hypotheses. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology ContDiff
namespace BridgeSpectrum
namespace Vision
namespace Lift
namespace Trial
open Pair

open Sew Sew.Regularity
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (B : PinnedGaussian μ) {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {ρ : ℝ}
    {h : Twice B} (p : ι → Parameters (explicitKernel B h))

theorem exp_limit (hB : BridgeLaw B)
    (ht : Tendsto (fun i => (p i).T) l (𝓝[>] 0)) (hr : Tendsto (fun i => (p i).tilt) l (𝓝 ρ))
    {b : ℝ} (hb : b < π^2/8) :
    let A := fun i => frame rfl (smooth_explicit B h) (p i)
    Tendsto (fun i => exp (b/(p i).T) * gap (A i).evaluation (A i).derivative) l (𝓝 0) := by
  have D := disintegration B (K := explicitKernel B h) rfl (represents_explicit B h)
  obtain ⟨_,hm,hn⟩ := occupation D ht hr
  obtain ⟨r,h₁,h₂,hmass⟩ := small_layer B p hB hb ht hr
  obtain ⟨C,_,htrial⟩ := trial rfl (smooth_explicit B h)
  let M := (C/r)^2
  let A := fun i => frame rfl (smooth_explicit B h) (p i)
  have he := (error_limit D p ht hr).pow 2
  rw [zero_pow (by norm_num : (2:ℕ) ≠ 0)] at he
  have ha : ∀ᶠ i in l, 0 ≤ gap (A i).evaluation (A i).derivative ∧
      gap (A i).evaluation (A i).derivative ≤
        (4*M*(p i).law.real (thin r))/Pair.variance (p i).data.m (p i).data.n := by
    filter_upwards [he.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)),
      close_angle (angle_limit ht hr)] with i hi hd
    obtain ⟨u,hu,he'⟩ := htrial (p i) (hd.trans (by norm_num)) r h₁ h₂
    exact ray_thin (p i) (u := u) hu hi.le (sq_nonneg _) he'
  have hv : Tendsto (fun i => Pair.variance (p i).data.m (p i).data.n) l
      (𝓝 (1/(1+exp (-π*ρ)) * (exp (-π*ρ)/(1+exp (-π*ρ))))) := by
    apply (hm.mul hn).congr'
    exact Eventually.of_forall fun i => by dsimp only [Pair.variance]; rw [mass_sum,div_one]
  have hu := (hmass.const_mul (4*M)).div hv (by positivity)
  rw [mul_zero,zero_div] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (ha.mono fun _ hi => mul_nonneg (exp_pos _).le hi.1) ?_
  filter_upwards [ha] with i hi
  refine (mul_le_mul_of_nonneg_left hi.2 (exp_pos _).le).trans ?_
  simp only [Pi.div_apply]
  exact le_of_eq (by ring)

/-- A single family of actual closed forms works simultaneously at all fixed rates
below the predicted barrier. No logarithm of a possibly vanishing gap is taken. -/
theorem wiener_exponential_upper [l.NeBot] (A : Wiener μ) {T r : ι → ℝ}
    (ht : Tendsto T l (𝓝[>] 0)) (hr : Tendsto r l (𝓝 ρ)) :
    let B := pinned A
    let K := explicitKernel B (twice_wiener A)
    ∃ p : ι → Parameters K,
    (∀ᶠ i in l, (p i).T = T i ∧ (p i).tilt = r i ∧
      (p i).law = law B (T i) (π/2-T i*r i)) ∧
    let F := fun i => frame rfl (smooth_explicit B (twice_wiener A)) (p i)
    ∀ b : ℝ, b < π^2/8 →
      Tendsto (fun i => exp (b/T i) * gap (F i).evaluation (F i).derivative) l (𝓝 0) := by
  let B := pinned A
  let K := explicitKernel B (twice_wiener A)
  have hvol : K.vol = (volume : Measure Pose).restrict fundamental := rfl
  obtain ⟨p,hp⟩ := parameters hvol ht hr
  have ht' : Tendsto (fun i => (p i).T) l (𝓝[>] 0) := ht.congr' (hp.mono fun _ h => h.1.symm)
  have hr' : Tendsto (fun i => (p i).tilt) l (𝓝 ρ) := hr.congr' (hp.mono fun _ h => h.2.symm)
  refine ⟨p,?_,fun b hb => (exp_limit B p (pinned_law A) ht' hr' hb).congr' ?_⟩
  · filter_upwards [hp] with i hi
    refine ⟨hi.1,hi.2,?_⟩
    rw [frame_law A (twice_wiener A),Parameters.angle,hi.1,hi.2]
  · filter_upwards [hp] with i hi
    rw [hi.1]

end Trial
end Lift
end Vision
end BridgeSpectrum

