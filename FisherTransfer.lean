import FisherVariance

/-! A local-to-global differentiability theorem for the two Fisher integrals. -/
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
variable {k : Pose → ℝ} {L : ℝ}

def obs (g : Derivatives → ℝ) (k : Pose → ℝ) (z : Pose) := k z*g (logData k z)

theorem Control.obs_limit (hk : Control k L) {g : Derivatives → ℝ}
    (hg : g ∈ observables) (z : Pose) : ‖obs g k z‖ ≤ 48*L := by
  have hh := obs_bound (data_bound hk.smooth hk.pos z) hg
  rw [obs,Real.norm_eq_abs,abs_mul,abs_of_pos (hk.pos z)]
  exact (mul_le_mul_of_nonneg_left hh (hk.pos z).le).trans (by linarith only [hk.bound z])

theorem Control.obs_per (hk : Control k L) {g : Derivatives → ℝ}
    (hg : g = gamma ∨ g = extra) (z : Pose) : obs g k (translate z) = obs g k z := by
  have hp : ∀ y, k (shifted 1 y) = k y := by simpa [shifted,translate] using hk.per
  have he := even_shift hk.smooth hk.pos hp z
  simp only [shifted,Int.cast_one,one_mul] at he
  rw [obs,obs,hk.per]
  rcases hg with rfl|rfl
  · exact congrArg (k z * ·) he.1
  · exact congrArg (k z * ·) he.2

theorem Control.hess_symm (hk : Control k L) (z u v : Pose) : hessAt k z u v = hessAt k z v u :=
  ((hk.smooth.log fun y => (hk.pos y).ne').contDiffAt (x := z)).isSymmSndFDerivAt (by simp) u v

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (A : Wiener μ)
    [IsProbabilityMeasure μ] {t : ℝ}

def diffObs (g : Derivatives → ℝ) (k : Pose → ℝ) (h : ℝ) (z : Pose) :=
  (run (pinned A) h (obs g k) z - obs g (run (pinned A) h k) z)/h

def Stable (k : Pose → ℝ) := ∀ h, 0 < h → ∃ C, Control (run (pinned A) h k) C

theorem profile_stable (ht : 0 < t) (d : ℝ) : Stable A (profile (pinned A) t d) := by
  intro h hh
  rw [run_profile A ht hh]
  exact profile_control _ (pinned_law A) (by positivity) _

theorem diffObs_meas (hk : Control k L) (hs : Stable A k) {h : ℝ} (hh : 0 < h)
    {g : Derivatives → ℝ} (hg : g ∈ observables) : Measurable (diffObs A g k h) := by
  obtain ⟨_,hc⟩ := hs h hh
  have hm := run_meas (pinned A) (pinned_law A) hh (f := obs g k)
    (obs_cont hk.smooth hk.pos hg).measurable (hk.obs_limit hg)
  exact (hm.sub (obs_cont hc.smooth hc.pos hg).measurable).div_const _

theorem fisher_time (ht : 0 < t) (d : ℝ) (z : Pose)
    {g G : Derivatives → ℝ} (hg : g = gamma ∨ g = extra) (hG : G = iter ∨ G = iterExtra)
    (hl : ∀ k L, Control k L → Stable A k →
      (∃ M, ∀ h, 0 < h → ∀ y, ‖diffObs A g k h y‖ ≤ M) ∧
      ∀ y, Tendsto (fun h => diffObs A g k h y) (𝓝[>] 0) (𝓝 (2*obs G k y)))
    (u : ℝ) (hu : u ∈ Ioo 0 (t/4)) :
    HasDerivAt (average (pinned A) t d z g) (2*average (pinned A) t d z G u) u := by
  have hm : g ∈ observables := by rcases hg with rfl|rfl <;> simp [observables]
  have hn : G ∈ observables := by rcases hG with rfl|rfl <;> simp [observables]
  refine backward_derivative isOpen_Ioo
    ((energy_cont _ d (pinned_law A) ht z hg).mono Ioo_subset_Icc_self)
    (continuousOn_const.mul (curvature_cont A ht d z hG)) ?_ hu
  intro r hr
  let k := legAt (pinned A) t d r
  let F := fun v => obs g (legAt (pinned A) t d v)
  have ht' := left_time ht (Ioo_subset_Icc_self hr)
  obtain ⟨M,hk⟩ : ∃ M, Control k M := profile_control _ (pinned_law A) ht' d
  have hs : Stable A k := profile_stable A ht' d
  obtain ⟨⟨N,hN⟩,hp⟩ := hl k M hk hs
  have e : 2*average (pinned A) t d z G r = run (pinned A) r (fun y => 2*obs G k y) z := by
    rw [run,integral_const_mul]; rfl
  rw [e]
  refine transfer_limit (pinned A) (pinned_law A) hr.1 z (F := F) (f := diffObs A g k)
    ?_ ?_ (fun _ hh => diffObs_meas A hk hs hh hm) hN
    (measurable_const.mul (obs_cont hk.smooth hk.pos hn).measurable) hp
  · intro v hv
    have hv' := left_time ht (show v ∈ Icc 0 (t/4) from ⟨hv.1.le,hv.2.trans hr.2.le⟩)
    obtain ⟨_,h'⟩ := profile_control (pinned A) (pinned_law A) hv' d
    exact ⟨(obs_cont h'.smooth h'.pos hm).measurable,_,h'.obs_limit hm⟩
  · intro h hh y
    have e : run (pinned A) h k = legAt (pinned A) t d (r-h) := by
      unfold k legAt
      rw [run_profile A ht' hh.1,show t-2*r+2*h=t-2*(r-h) by ring]
    rw [diffObs,e]

end Regularity
end Sew
end Lift
end Vision
end BridgeSpectrum
