import FisherTransfer

/-! Exact derivative of the planar Fisher integral, using invariance under changes of orthonormal planar frame. -/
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

theorem plane_frame (D : Pose →L[ℝ] ℝ) (z : Pose) :
    D (direction 0 z)^2+D (Y z)^2 = D (1,0,0)^2+D (0,1,0)^2 := by
  have e : direction 0 z = cos z.2.2 • ((1,0,0) : Pose) + sin z.2.2 • ((0,1,0) : Pose) := by
    ext <;> simp [direction]
  have f : Y z = (-sin z.2.2) • ((1,0,0) : Pose) + cos z.2.2 • ((0,1,0) : Pose) := by
    ext <;> simp [Y]
  rw [e,f,map_add,map_add,map_smul,map_smul,map_smul,map_smul]
  simp only [smul_eq_mul]
  linear_combination (D (1,0,0)^2+D (0,1,0)^2)*Real.sin_sq_add_cos_sq z.2.2

variable {k : Pose → ℝ} {L : ℝ}

theorem extra_eq (hk : Control k L) (y z : Pose) :
    obs extra k y = S k y (direction 0 z)^2 + S k y (Y z)^2 := by
  simp only [obs,extra,logData,S,scoreAt,mul_pow,sq_sqrt (hk.pos y).le,← mul_add,plane_frame]

theorem extra_cost (hk : Control k L) (z : Pose) :
    tangentCost k z (direction 0 z) + tangentCost k z (Y z) = obs iterExtra k z := by
  simp only [tangentCost,show (direction 0 z).2.2 = 0 from rfl,show (Y z).2.2=0 from rfl,
    zero_mul,add_zero,hk.hess_symm z (direction 1 z) (direction 0 z),
    hk.hess_symm z (direction 1 z) (Y z)]
  unfold hessAt obs iterExtra logData
  dsimp; ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (A : Wiener μ)
    [IsProbabilityMeasure μ] {h : ℝ}

theorem extra_gap (hk : Control k L) (hs : Stable A k) (hh : 0 < h) (z : Pose) :
    diffObs A extra k h z =
      carryGap A k h z (direction 0 z)+carryGap A k h z (Y z) := by
  obtain ⟨_,hc⟩ := hs h hh
  have hm : extra ∈ observables := by simp [observables]
  have e : run (pinned A) h (obs extra k) z =
      ∫ w, carried A k h z (direction 0 z) w^2 + carried A k h z (Y z) w^2 ∂sampleLaw μ := by
    rw [sample_run A hh z (f := obs extra k) (obs_cont hk.smooth hk.pos hm).measurable (hk.obs_limit hm)
      (hk.obs_per (Or.inr rfl))]
    apply integral_congr_ae
    filter_upwards with w
    rw [extra_eq hk _ z]
    simp only [carried,push,show (direction 0 z).2.2=0 from rfl,
      show (Y z).2.2=0 from rfl,mul_zero,zero_smul,add_zero]
  have hx := (carry_split A hk hh z _ (unit_frame z).1).1
  have hy := (carry_split A hk hh z _ (unit_frame z).2.2).1
  rw [integral_add hx hy] at e
  rw [diffObs,e,extra_eq hc z z,carryGap,carryGap]
  ring

theorem extra_local (hk : Control k L) (hs : Stable A k) :
    (∃ M, ∀ h, 0 < h → ∀ y, ‖diffObs A extra k h y‖ ≤ M) ∧
      ∀ y, Tendsto (fun h => diffObs A extra k h y) (𝓝[>] 0) (𝓝 (2*obs iterExtra k y)) := by
  constructor
  · refine ⟨varCap A L+varCap A L,fun h hh y => ?_⟩
    obtain ⟨_,hc⟩ := hs h hh
    rw [extra_gap A hk hs hh]
    exact (norm_add_le _ _).trans (add_le_add (carried_bound A hk hh hc y _ (unit_frame y).1)
      (carried_bound A hk hh hc y _ (unit_frame y).2.2))
  intro y
  rw [← extra_cost hk,mul_add]
  refine ((carried_limit A hk hs y _ (unit_frame y).1).add
    (carried_limit A hk hs y _ (unit_frame y).2.2)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact (extra_gap A hk hs hh y).symm

theorem extra_time {t : ℝ} (ht : 0 < t) (d : ℝ) (z : Pose)
    (u : ℝ) (hu : u ∈ Ioo 0 (t/4)) :
    HasDerivAt (average (pinned A) t d z extra)
      (2*average (pinned A) t d z iterExtra u) u :=
  fisher_time A ht d z (Or.inr rfl) (Or.inr rfl) (fun _ _ => extra_local A) u hu

end Regularity
end Sew
end Lift
end Vision
end BridgeSpectrum
