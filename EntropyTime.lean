import MovingSample
import BackwardSlope

/-! The first time identity for the actual Wiener heat kernel, with no parabolic hypothesis. -/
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

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (B : PinnedGaussian μ)
variable [IsProbabilityMeasure μ]

theorem run_bound {u : ℝ} (hu : 0 ≤ u) {k : Pose → ℝ} {L : ℝ}
    (h : ∀ y, ‖k y‖ ≤ L) (z : Pose) : ‖run B u k z‖ ≤ L := by
  haveI := flow_probability B hu z
  exact (norm_integral_le_of_norm_le (integrable_const L) (Eventually.of_forall h)).trans (by simp)

theorem transfer_limit (hB : BridgeLaw B) {u M : ℝ} (hu : 0 < u) (z : Pose)
    {F f : ℝ → Pose → ℝ} {g : Pose → ℝ}
    (hF : ∀ v ∈ Ioc 0 u, Measurable (F v) ∧ ∃ L, ∀ y, ‖F v y‖ ≤ L)
    (he : ∀ h ∈ Ioo 0 u, ∀ y, f h y = (run B h (F u) y - F (u-h) y)/h)
    (hm : ∀ h, 0 < h → Measurable (f h))
    (hb : ∀ h, 0 < h → ∀ y, ‖f h y‖ ≤ M) (hg : Measurable g)
    (hp : ∀ y, Tendsto (fun h => f h y) (𝓝[>] 0) (𝓝 (g y))) :
    Tendsto (fun h => (expectation B z F u-expectation B z F (u-h))/h)
      (𝓝[>] 0) (𝓝 (run B u g z)) := by
  refine (move_limit B hB hu z hm hb hg hp).congr' ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hu)] with h hh h'
  have hp := sub_pos.mpr h'
  haveI := flow_probability B hp.le z
  obtain ⟨hq,L,hL⟩ := hF u (right_mem_Ioc.mpr hu)
  obtain ⟨hv,N,hN⟩ := hF (u-h) ⟨hp,sub_le_self _ (le_of_lt hh)⟩
  have hi : Integrable (run B h (F u)) (flow B z (u-h)) :=
    bounded_int (run_meas B hB hh hq hL) (run_bound B (le_of_lt hh) hL)
  have hj : Integrable (F (u-h)) (flow B z (u-h)) := bounded_int hv hN
  rw [run,funext (he h ⟨hh,h'⟩),integral_div,integral_sub hi hj]
  have e := run_compose B hB hp hh z hq hL
  rw [sub_add_cancel] at e
  exact congrArg (fun v => (v-expectation B z F (u-h))/h) e

theorem profile_control (hB : BridgeLaw B) {t : ℝ} (ht : 0 < t) (d : ℝ) :
    ∃ L, Control (profile B t d) L := by
  obtain ⟨L,_,h⟩ := global_gain B hB ht t d
  refine ⟨L,twice_of_bridge B hB t ht d,positive_profile B hB ht d,?_,h _ ⟨le_rfl,le_rfl⟩⟩
  intro z
  simpa [shifted,translate] using shift_profile B t d 1 z

variable (A : Wiener μ)

theorem defect_meas {k : Pose → ℝ} {L : ℝ} (hk : Control k L) {h : ℝ} (hh : 0 < h) :
    Measurable (defect A k h) := by
  have hl := run_meas (pinned A) (pinned_law A) hh hk.smooth.continuous.measurable (fun x => (hk.jet x).val)
  have hm := run_meas (pinned A) (pinned_law A) hh hk.ent_cont.measurable hk.ent_bound
  exact (hm.sub (hl.mul hl.log)).div_const _

theorem entropy_backward {t : ℝ} (ht : 0 < t) (d : ℝ) (z : Pose)
    (u : ℝ) (hu : u ∈ Ioo 0 (t/4)) :
    Tendsto (fun h => (entropy (pinned A) t d z u-entropy (pinned A) t d z (u-h))/h)
      (𝓝[>] 0) (𝓝 (average (pinned A) t d z gamma u)) := by
  let k := legAt (pinned A) t d u
  let F := fun v => ent (legAt (pinned A) t d v)
  obtain ⟨L,hk⟩ : ∃ L, Control k L :=
    profile_control _ (pinned_law A) (left_time ht (Ioo_subset_Icc_self hu)) d
  refine transfer_limit (pinned A) (pinned_law A) hu.1 z
    (F := F) (f := defect A k) (g := integrand (pinned A) t d u gamma)
    ?_ ?_ (fun _ hh => defect_meas A hk hh) (fun _ hh => defect_bound A hk hh)
    (obs_cont hk.smooth hk.pos (g := gamma) (by simp [observables])).measurable
    (local_entropy A hk)
  · intro v hv
    have hv' := left_time ht (show v ∈ Icc 0 (t/4) from ⟨hv.1.le,hv.2.trans hu.2.le⟩)
    obtain ⟨M,hm⟩ := profile_control (pinned A) (pinned_law A) hv' d
    exact ⟨hm.ent_cont.measurable,_,hm.ent_bound⟩
  · intro h hh y
    have e : run (pinned A) h k = legAt (pinned A) t d (u-h) := by
      funext x
      have hn := leg_martingale (pinned A) (pinned_law A) (sub_lt_self u hh.1)
        (show 2*u < t by linarith [hu.2]) d x
      rw [sub_sub_cancel] at hn
      exact hn
    rw [defect,e]

theorem entropy_time {t : ℝ} (ht : 0 < t) (d : ℝ) (z : Pose)
    (u : ℝ) (hu : u ∈ Ioo 0 (t/4)) :
    HasDerivAt (entropy (pinned A) t d z) (average (pinned A) t d z gamma u) u :=
  backward_derivative isOpen_Ioo
    ((entropy_cont _ d (pinned_law A) ht z).mono Ioo_subset_Icc_self)
    ((energy_cont _ d (pinned_law A) ht z (Or.inl rfl)).mono Ioo_subset_Icc_self)
    (entropy_backward A ht d z) hu

end Regularity
end Sew
end Lift
end Vision
end BridgeSpectrum
