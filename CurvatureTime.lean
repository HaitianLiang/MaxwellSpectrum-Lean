import TransportTime

/-! Continuity of the two iterated carré du champ integrals on the open interpolation interval. -/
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

def scoreAt (k : Pose → ℝ) (z v : Pose) := fderiv ℝ (fun y => log (k y)) z v
def hessAt (k : Pose → ℝ) (z u v : Pose) := fderiv ℝ (fderiv ℝ (fun y => log (k y))) z u v

variable {k : Pose → ℝ} {L : ℝ}

theorem score_formula (hk : ContDiff ℝ 2 k) {z : Pose} (hp : 0 < k z) (v : Pose) :
    scoreAt k z v = fderiv ℝ k z v / k z := by
  change fderiv ℝ (log ∘ k) z v = _
  rw [((Real.hasDerivAt_log hp.ne').comp_hasFDerivAt z (d₁ hk z).hasFDerivAt).fderiv,
    ContinuousLinearMap.smul_apply,smul_eq_mul,div_eq_inv_mul]

theorem hess_formula (hk : Control k L) (z u v : Pose) :
    hessAt k z u v = (fderiv ℝ (fderiv ℝ k) z u v * k z -
      fderiv ℝ k z v * fderiv ℝ k z u)/(k z)^2 := by
  have h := ray_grad (hk.smooth.log fun x => (hk.pos x).ne') z u v
  change HasDerivAt (fun r : ℝ => scoreAt k (z+r • u) v) (hessAt k z u v) 0 at h
  simp_rw [fun y => score_formula hk.smooth (hk.pos y) v] at h
  have h₁ : k (z+(0:ℝ) • u) ≠ 0 := (hk.pos _).ne'
  simpa using h.unique ((ray_grad hk.smooth z u v).div (ray_test (d₁ hk.smooth) z u) h₁)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (A : Wiener μ)
    [IsProbabilityMeasure μ] {t : ℝ}

theorem log_time (ht : 0 < t) (d : ℝ) (z u v : Pose) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ContinuousAt (fun r => scoreAt (profile (pinned A) r d) z u) t ∧
    ContinuousAt (fun r => hessAt (profile (pinned A) r d) z u v) t := by
  let k := fun r => profile (pinned A) r d
  have hk : ContinuousAt (fun r => k r z) t := profile_time _ (pinned_law A) ht d z
  have hp : 0 < k t z := positive_profile _ (pinned_law A) ht d z
  have hD (w : Pose) (hw : ‖w‖ ≤ 1) : ContinuousAt (fun r => fderiv ℝ (k r) z w) t :=
    gradient_joint _ (pinned_law A) ht d (T := id) (y := fun _ => z) tendsto_id
      tendsto_const_nhds (v := fun _ => w) continuous_const (fun _ => hw)
  constructor
  · refine ((hD u hu).div hk hp.ne').congr ?_
    filter_upwards [lt_mem_nhds ht] with r hr
    exact (score_formula (twice_of_bridge _ (pinned_law A) r hr d)
      (positive_profile _ (pinned_law A) hr d z) _).symm
  · refine ((((hessian_time A ht d z u v).mul hk).sub ((hD v hv).mul (hD u hu))).div
      (hk.pow 2) (pow_ne_zero _ hp.ne')).congr ?_
    filter_upwards [lt_mem_nhds ht] with r hr
    obtain ⟨_,h⟩ := profile_control _ (pinned_law A) hr d
    exact (hess_formula h _ _ _).symm

theorem curvature_cont (ht : 0 < t) (d : ℝ) (z : Pose)
    {g : Derivatives → ℝ} (hg : g = iter ∨ g = iterExtra) :
    ContinuousOn (average (pinned A) t d z g) (Ioo 0 (t/4)) := by
  obtain ⟨M,_,hM⟩ := global_obs _ (pinned_law A) (half_pos ht) t d
  have hm : g ∈ observables := by rcases hg with rfl|rfl <;> simp [observables]
  intro r hr
  refine expect_positive _ z (pinned_law A) hr.1 hr (fun _ hv => hv.1.le)
    (f := fun s => integrand (pinned A) t d s g)
    (fun _ hv => flow_int _ (pinned_law A) t d z hv.1.le (left_time ht (Ioo_subset_Icc_self hv)) hm)
    (fun s hs => hM _ ⟨by linarith [hs.2],by linarith [hs.1]⟩ g hm) ?_
  intro y
  have hs := left_time ht (Ioo_subset_Icc_self hr)
  have h := log_time A hs d y
  obtain ⟨hx,hv,hy⟩ := unit_frame y
  have ha := h _ _ hx hx
  have hb := h _ _ hx hv
  have hc := h _ _ hv hv
  have hd := h _ _ hy hv
  have he := h _ _ hx hy
  have hf : ContinuousAt (fun s => g (logData (profile (pinned A) s d) y)) (t-2*r) := by
    rcases hg with rfl|rfl
    · exact ((((((ha.2.pow 2).add (hb.2.pow 2)).add ((hb.2.add hd.1).pow 2)).add (hc.2.pow 2)).add
        ((continuousAt_const.mul ha.1).mul hd.2)).sub (ha.1.pow 2)).sub ((continuousAt_const.mul hc.1).mul he.2)
    · exact (((ha.2.pow 2).add (he.2.pow 2)).add (hb.2.pow 2)).add (hd.2.pow 2)
  exact (((profile_time _ (pinned_law A) hs d y).mul hf).comp (f := fun s => t-2*s)
    (x := r) (by fun_prop)).continuousWithinAt

end Regularity
end Sew
end Lift
end Vision
end BridgeSpectrum
