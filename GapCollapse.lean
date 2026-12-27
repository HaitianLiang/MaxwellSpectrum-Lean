import TrialGap
import ReverseEstimate

/-! Collapse of the actual closed-form spectral gap in the critical window, from Wiener data alone. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology ContDiff
namespace BridgeSpectrum
namespace Vision
namespace Lift
namespace Trial
open Pair

open Sew Sew.Regularity
variable {K : Kernel Pose} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]

theorem gap_limit (hvol : K.vol = (volume : Measure Pose).restrict fundamental) (hK : SmoothKernel K)
    {B : Noise μ} (D : Disintegration K B) (p : ι → Parameters K) {ρ : ℝ}
    (ht : Tendsto (fun i => (p i).T) l (𝓝[>] 0)) (hr : Tendsto (fun i => (p i).tilt) l (𝓝 ρ)) :
    let A := fun i => frame hvol hK (p i)
    Tendsto (fun i => gap (A i).evaluation (A i).derivative) l (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := trial hvol hK
  let M := (C / (1/2))^2
  have he := (error_limit D p ht hr).pow 2
  rw [zero_pow (by norm_num : (2:ℕ) ≠ 0)] at he
  have hs := he.const_mul (4*M)
  rw [mul_zero] at hs
  let A := fun i => frame hvol hK (p i)
  have hh : ∀ᶠ i in l, 0 ≤ gap (A i).evaluation (A i).derivative ∧
      gap (A i).evaluation (A i).derivative ≤ 4*M*scaleError (p i)^2 := by
    filter_upwards [he.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)),
      close_angle (angle_limit ht hr)] with i hi ha
    obtain ⟨u,hu,hb⟩ := h (p i) (ha.trans (by norm_num)) (1/2) (by norm_num) le_rfl
    exact ray (p i) (u := u) hu hi.le (sq_nonneg _) hb
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
    (hh.mono fun _ h => h.1) (hh.mono fun _ h => h.2)

/-- The unscaled limit requires neither a score bound nor a gate estimate. -/
theorem wiener_collapse [l.NeBot] (A : Wiener μ) {T r : ι → ℝ} {ρ : ℝ}
    (ht : Tendsto T l (𝓝[>] 0)) (hr : Tendsto r l (𝓝 ρ)) :
    let B := pinned A
    let K := explicitKernel B (twice_wiener A)
    ∃ p : ι → Parameters K,
    (∀ᶠ i in l, (p i).T = T i ∧ (p i).tilt = r i ∧
      (p i).law = law B (T i) (π/2-T i*r i)) ∧
    let F := fun i => frame rfl (smooth_explicit B (twice_wiener A)) (p i)
    Tendsto (fun i => gap (F i).evaluation (F i).derivative) l (𝓝 0) := by
  let B := pinned A
  let K := explicitKernel B (twice_wiener A)
  have hvol : K.vol = (volume : Measure Pose).restrict fundamental := rfl
  obtain ⟨p,hp⟩ := parameters hvol ht hr
  have ht' : Tendsto (fun i => (p i).T) l (𝓝[>] 0) := ht.congr' (hp.mono fun _ h => h.1.symm)
  have hr' : Tendsto (fun i => (p i).tilt) l (𝓝 ρ) := hr.congr' (hp.mono fun _ h => h.2.symm)
  have D := disintegration B hvol (represents_explicit B (twice_wiener A))
  refine ⟨p,?_,gap_limit hvol (smooth_explicit B (twice_wiener A)) D p ht' hr'⟩
  filter_upwards [hp] with i hi
  refine ⟨hi.1,hi.2,?_⟩
  rw [frame_law A (twice_wiener A),Parameters.angle,hi.1,hi.2]

end Trial
end Lift
end Vision
end BridgeSpectrum

