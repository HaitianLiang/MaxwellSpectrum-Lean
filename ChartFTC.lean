import Dense
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
/-! Fubini on a single angular period. The spatial boundary is controlled by
compact spatial support and the angular endpoints cancel by periodicity. -/
noncomputable section
open MeasureTheory Filter Real Set Metric
open scoped Topology
namespace BridgeSpectrum
namespace Vision

def base : Measure Pose := (volume : Measure Pose).restrict fundamental

theorem base_prod : base =
    (volume : Measure ℝ).prod ((volume : Measure ℝ).prod
      ((volume : Measure ℝ).restrict (Ico 0 π))) := by
  have h : fundamental = (univ : Set ℝ) ×ˢ ((univ : Set ℝ) ×ˢ Ico 0 π) := by
    ext x; simp [fundamental]
  unfold base
  rw [h]
  change ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))).restrict _ = _
  rw [← Measure.prod_restrict,← Measure.prod_restrict,Measure.restrict_univ]

theorem base_integrable {f : Pose → ℝ} (hc : Continuous f) {R : ℝ}
    (hr : ∀ x, R < radius x → f x = 0) : Integrable f base := by
  let S := closedBall (0:Pose) (max R π)
  have hs : IsCompact S := isCompact_closedBall _ _
  have hi : IntegrableOn f S (volume : Measure Pose) :=
    hc.continuousOn.integrableOn_compact hs
  have hχ := hi.integrable_indicator hs.measurableSet
  apply (hχ.mono_measure (Measure.restrict_le_self (s := fundamental))).congr
  filter_upwards [ae_restrict_mem (μ := (volume : Measure Pose)) fundamental_measurable] with x hx
  by_cases h : R < radius x
  · by_cases hz : x ∈ S <;> simp [hz,hr x h]
  · have hq : ‖x.2.2‖ ≤ π := by rw [Real.norm_eq_abs,abs_of_nonneg hx.1]; exact hx.2.le
    have hp := max_le_iff.mp (le_of_not_gt h : max ‖x.1‖ ‖x.2.1‖ ≤ R)
    apply Set.indicator_of_mem
    rw [mem_closedBall,dist_zero_right,Prod.norm_def,Prod.norm_def]
    exact max_le (hp.1.trans (le_max_left _ _))
      (max_le (hp.2.trans (le_max_left _ _)) (hq.trans (le_max_right _ _)))

theorem spatial_ftc {f g : ℝ → ℝ} {R : ℝ}
    (hd : ∀ x, HasDerivAt f (g x) x) (hr : ∀ x, R < ‖x‖ → f x = 0) :
    (∫ x, g x) = 0 := by
  by_cases hi : Integrable g
  · have hb : Tendsto f atBot (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_lt_atBot (-R)] with x hx
      exact (hr _ (by rw [Real.norm_eq_abs]; linarith [neg_le_abs x])).symm
    have ht : Tendsto f atTop (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop R] with x hx
      exact (hr _ (by rw [Real.norm_eq_abs]; exact hx.trans_le (le_abs_self x))).symm
    rw [integral_of_hasDerivAt_of_tendsto hd hi hb ht, sub_zero]
  exact integral_undef hi

theorem angular_ftc {f g : ℝ → ℝ}
    (hd : ∀ x, HasDerivAt f (g x) x) (hc : Continuous g) (hp : f π = f 0) :
    (∫ x in Ico 0 π, g x) = 0 := by
  rw [← integral_Icc_eq_integral_Ico, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le pi_pos.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (hc.intervalIntegrable _ _),hp,sub_self]

def dx (f : Pose → ℝ) (x : Pose) := fderiv ℝ f x (1,0,0)
def dy (f : Pose → ℝ) (x : Pose) := fderiv ℝ f x (0,1,0)
def dt (f : Pose → ℝ) (x : Pose) := fderiv ℝ f x (0,0,1)

structure Spatial (f : Pose → ℝ) (R : ℝ) : Prop where
  C1 : ContDiff ℝ 1 f
  outside : ∀ x, R < radius x → f x = 0

namespace Spatial
variable {f : Pose → ℝ} {R : ℝ} (h : Spatial f R)
include h

theorem outside_deriv {x : Pose} (hx : R < radius x) : fderiv ℝ f x = 0 := by
  have hc : Continuous radius := by unfold radius; fun_prop
  have he : f =ᶠ[𝓝 x] fun _ => (0:ℝ) :=
    ((hc.tendsto x).eventually (lt_mem_nhds hx)).mono fun y hy => h.outside y hy
  rw [he.fderiv_eq,fderiv_const]; rfl

theorem x_zero : (∫ z, dx f z ∂base) = 0 := by
  rw [base_prod]
  by_cases hi : Integrable (dx f) ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod
        ((volume : Measure ℝ).restrict (Ico 0 π))))
  · rw [integral_prod_symm _ hi]
    have hz (y : ℝ × ℝ) : (∫ x, dx f (x,y)) = 0 := by
      apply spatial_ftc (f := fun x => f (x,y)) (R := R)
      · intro x
        exact ((h.C1.differentiable le_rfl _).hasFDerivAt.comp_hasDerivAt x
          ((hasDerivAt_id' x).prodMk (hasDerivAt_const x y)))
      · exact fun x hx => h.outside _ (hx.trans_le (le_max_left _ _))
    simp only [hz,integral_zero]
  exact integral_undef hi

theorem y_zero : (∫ z, dy f z ∂base) = 0 := by
  let m := (volume : Measure ℝ).restrict (Ico 0 π)
  rw [base_prod]
  by_cases hi : Integrable (dy f) ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod m))
  · rw [integral_prod _ hi]
    have hz (x : ℝ) : (∫ y, dy f (x,y) ∂(volume : Measure ℝ).prod m) = 0 := by
      by_cases hy : Integrable (fun y => dy f (x,y)) ((volume : Measure ℝ).prod m)
      · rw [integral_prod_symm _ hy]
        have hz' (t : ℝ) : (∫ y, dy f (x,y,t)) = 0 := by
          apply spatial_ftc (f := fun y => f (x,y,t)) (R := R)
          · intro y
            exact ((h.C1.differentiable le_rfl _).hasFDerivAt.comp_hasDerivAt y
              ((hasDerivAt_const y x).prodMk ((hasDerivAt_id' y).prodMk (hasDerivAt_const y t))))
          · exact fun y hy' => h.outside _ (hy'.trans_le (le_max_right _ _))
        simp only [hz',integral_zero]
      exact integral_undef hy
    simp only [hz,integral_zero]
  exact integral_undef hi

theorem t_zero (hp : ∀ x, f (translate x) = f x) : (∫ z, dt f z ∂base) = 0 := by
  let m := (volume : Measure ℝ).restrict (Ico 0 π)
  rw [base_prod]
  by_cases hi : Integrable (dt f) ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod m))
  · rw [integral_prod _ hi]
    have hz (x : ℝ) : (∫ y, dt f (x,y) ∂(volume : Measure ℝ).prod m) = 0 := by
      by_cases hy : Integrable (fun y => dt f (x,y)) ((volume : Measure ℝ).prod m)
      · rw [integral_prod _ hy]
        have hz' (y : ℝ) : (∫ t, dt f (x,y,t) ∂m) = 0 := by
          apply angular_ftc (f := fun t => f (x,y,t))
          · intro t
            exact ((h.C1.differentiable le_rfl _).hasFDerivAt.comp_hasDerivAt t
              ((hasDerivAt_const t x).prodMk ((hasDerivAt_const t y).prodMk (hasDerivAt_id' t))))
          · exact ((h.C1.continuous_fderiv le_rfl).clm_apply
              (continuous_const (y := ((0,0,1):Pose)))).comp
                (show Continuous (fun t : ℝ => ((x,y,t):Pose)) by fun_prop)
          · simpa [translate] using hp (x,y,0)
        simp only [hz',integral_zero]
      exact integral_undef hy
    simp only [hz,integral_zero]
  exact integral_undef hi

end Spatial
end Vision
end BridgeSpectrum
