import MassFloor
import MassSlow

/-! The actual conditional measure dominates each unwrapped leg pair, even for test functions depending on all spatial coordinates. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


def patchIntegral (t : ℝ) (g : Full n → ℝ≥0∞) (y : Coord n) :=
  ∫⁻ q in Metric.ball (0:Space n) t, g (quotientPoint (y,q))

theorem patch_meas (t : ℝ) {g : Full n → ℝ≥0∞} (hg : Measurable g) :
    Measurable (patchIntegral t g) :=
  (hg.comp ((project_meas.comp measurable_fst).prodMk measurable_snd)).lintegral_prod_right'

theorem weight_minor (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t) (hs : speed n t ≤ 1)
    (b y : Coord n) {q : Space n} (hq : ‖q‖ ≤ t) :
    (prefloor n t * cushion n)^2 * radial t (b-y) ≤
      wrapped t b * (profile hn t 0 y q * density hn t (y,q) (b,0)) := by
  have hu : radial t (b-y) * profile hn t y (b-y) q ≤ wrapped t b * density hn t (y,q) (b,0) := by
    simp only [density,refold,zero_sub,profile_even,← ENNReal.tsum_mul_left]
    refine le_trans ?_ (ENNReal.le_tsum (f := fun k => wrapped t b *
      (radial t (leg y b k) * (profile hn t y (leg y b k) q / wrapped t b))) 0)
    simp only [leg,shift_zero,zero_sub,← sub_eq_add_neg,div_eq_mul_inv]
    conv_lhs => rw [← one_mul (radial _ _ * _),← ENNReal.mul_inv_cancel (wrapped_range ht b).1.ne'
      (wrapped_range ht b).2.ne]
    exact le_of_eq (by ac_rfl)
  rw [mul_left_comm (wrapped t b),sq,mul_assoc,mul_comm _ (radial _ _)]
  exact mul_le_mul' (profile_floor hn ht hs _ _ hq)
    ((mul_le_mul_left' (profile_floor hn ht hs y (b-y) hq) _).trans hu)

theorem patch_minor (hn : 3 ≤ n) {T : ℝ} (ht : 0 < T) (hs : speed n (T/2) ≤ 1)
    (i : Fin n) {g : Full n → ℝ≥0∞} (hg : Measurable g) :
    (prefloor n (T/2) * cushion n)^2 *
      (∫⁻ y, radial (T/2) (ray i-y) * patchIntegral (T/2) g y ∂angleLaw n (T/2)) ≤
    massFactor hn T (ray i) * (∫⁻ x, g x.val ∂maxwellMeasure hn T) := by
  let b := ray i
  let t := T/2
  let B : Full n := quotientPoint (b,0)
  let f := fun z : Full n => density hn t (liftState hn z) (b,0) * g z
  have hf : Measurable f :=
    (joint_apply (density_joint hn _) (liftState_meas hn) measurable_const).mul hg
  have h := bayes_formula (prior hn T) hn (half_pos ht) B (g := fun x => g x.val)
    (hg.comp measurable_subtype_coe)
  have he (x : State n) : likelihood hn t B x * g x.val = f x.val :=
    congrArg (· * g x.val) (density_end hn t _ (liftState_spec hn B))
  have hu : Measurable (fun y => ∫⁻ q, profile hn t 0 y q * f (shifted (0,0) y q)) :=
    ((profile_meas hn t 0 measurable_fst measurable_snd).mul
      (hf.comp (shifted_joint (0,0)))).lintegral_prod_right'
  rw [← maxwell_same hn T i,massFactor,mul_assoc,midBridge,h]
  change _ ≤ wrapped t b * (∫⁻ x, likelihood hn t B x * g x.val ∂prior hn T)
  simp_rw [he]
  have h₀ : ∑ i, ((0,0) : Cover n).1 i = 0 := by simp
  have hm := ((radial_meas t).comp (measurable_const (a := b) |>.sub measurable_id)).mul (patch_meas t hg)
  simp only [Function.comp_def,id_eq] at hm
  rw [prior,startPoint,endpoint_identity hn (half_pos ht) (0,0) h₀ hf,
    ← lintegral_const_mul _ hu,← lintegral_const_mul _ hm]
  refine lintegral_mono fun y => ?_
  have hv : Measurable (fun q : Space n => g (quotientPoint (y,q))) :=
    hg.comp ((measurable_const (a := project y)).prodMk (measurable_id (α := Space n)))
  have hh : Measurable (fun q : Space n => profile hn t 0 y q * f (shifted (0,0) y q)) :=
    (profile_meas hn t 0 measurable_const measurable_id).mul
      (hf.comp (joint_apply (shifted_joint (0,0)) measurable_const measurable_id))
  rw [patchIntegral,← mul_assoc,← lintegral_const_mul _ hv,← lintegral_const_mul _ hh]
  refine le_trans ?_ (setLIntegral_le_lintegral (Metric.ball (0:Space n) t) _)
  refine setLIntegral_mono' measurableSet_ball fun q hq => ?_
  have hev : f (shifted (0,0) y q) = density hn t (y,q) (b,0) * g (quotientPoint (y,q)) := by
    simp only [shifted,zero_add,f]
    exact congrArg (· * g (quotientPoint (y,q))) (density_start hn t _ (liftState_spec hn (quotientPoint (y,q))))
  rw [hev,← mul_assoc (profile _ _ _ _ _),← mul_assoc (wrapped _ _)]
  exact mul_le_mul_right' (weight_minor hn (half_pos ht) hs b y
    (le_of_lt (by simpa only [Metric.mem_ball,dist_zero_right] using hq))) _

end Roots
end MaxwellNetwork
