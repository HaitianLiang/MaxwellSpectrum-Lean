import MassCeiling

/-! Unfolding the angular law of the two-step conditional midpoint. All spatial variables are integrated out. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


def sliceTerm (hn : 3 ≤ n) (t : ℝ) (b y : Coord n) (k : Shift n) :=
  radial t (leg y b k) * sliceWeight hn t y (leg y b k)

def angularSum (hn : 3 ≤ n) (t : ℝ) (b y : Coord n) := ∑' k, sliceTerm hn t b y k

theorem slice_meas (hn : 3 ≤ n) (t : ℝ) (b : Coord n) (k : Shift n) :
    Measurable fun y => sliceTerm hn t b y k := by
  have hl : Measurable (fun y => leg y b k) :=
    measurable_const.add (measurable_const.sub measurable_id)
  exact ((radial_meas t).comp hl).mul
    (((profile_meas hn t 0 measurable_fst measurable_snd).mul
      (profile_joint hn t measurable_fst (hl.comp measurable_fst) measurable_snd)).lintegral_prod_right')

theorem angular_meas (hn : 3 ≤ n) (t : ℝ) (b : Coord n) :
    Measurable (angularSum hn t b) := Measurable.ennreal_tsum (slice_meas hn t b)

theorem spatial_reduce (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t) (b y : Coord n) (a : ℝ≥0∞) :
    wrapped t b * (∫⁻ q, profile hn t 0 y q * (density hn t (y,q) (b,0) * a)) =
      angularSum hn t b y * a := by
  let F := fun (k : Shift n) (q : Space n) =>
    profile hn t 0 y q * profile hn t y (leg y b k) q
  have hm (k) : Measurable (F k) := (profile_meas hn t 0 measurable_const measurable_id).mul
    (profile_meas hn t y measurable_const measurable_id)
  let H := fun (k : Shift n) (q : Space n) => radial t (leg y b k) * F k q * a
  have hh (k) : Measurable (H k) := (measurable_const.mul (hm k)).mul_const _
  have hc : Measurable (fun q : Space n => profile hn t 0 y q * (density hn t (y,q) (b,0) * a)) :=
    (profile_meas hn t 0 measurable_const measurable_id).mul
      ((joint_apply (density_joint hn _) (measurable_const.prodMk measurable_id) measurable_const).mul_const _)
  have he (q : Space n) : wrapped t b * (profile hn t 0 y q * (density hn t (y,q) (b,0) * a)) =
      ∑' k, H k q := by
    simp only [density,refold,zero_sub,profile_even,← ENNReal.tsum_mul_right,← ENNReal.tsum_mul_left]
    refine tsum_congr fun k => ?_
    unfold H F
    rw [div_eq_mul_inv]
    have h := ENNReal.mul_inv_cancel (wrapped_range ht b).1.ne' (wrapped_range ht b).2.ne
    conv_rhs => rw [← one_mul (radial t _ * _ * _),← h]
    ac_rfl
  rw [← lintegral_const_mul _ hc]
  simp_rw [he]
  rw [lintegral_tsum (fun k => (hh k).aemeasurable),angularSum,← ENNReal.tsum_mul_right]
  refine tsum_congr fun k => ?_
  unfold H
  rw [lintegral_mul_const _ (measurable_const.mul (hm k)),lintegral_const_mul _ (hm k)]
  rfl

def massFactor (hn : 3 ≤ n) (T : ℝ) (b : Coord n) :=
  wrapped (T/2) b * evidence (prior hn T) hn (T/2) (quotientPoint (b,0))

theorem angular_formula (hn : 3 ≤ n) {T : ℝ} (ht : 0 < T) (b : Coord n)
    {g : Torus n → ℝ≥0∞} (hg : Measurable g) :
    massFactor hn T b * (∫⁻ x, g x.val.1 ∂midBridge hn T (b,0)) =
      ∫⁻ y, angularSum hn (T/2) b y * g (project y) ∂angleLaw n (T/2) := by
  let t := T/2
  let B : Full n := quotientPoint (b,0)
  let f := fun z : Full n => density hn t (liftState hn z) (b,0) * g z.1
  have hf : Measurable f :=
    (joint_apply (density_joint hn _) (liftState_meas hn) measurable_const).mul (hg.comp measurable_fst)
  have h := bayes_formula (prior hn T) hn (half_pos ht) B (g := fun x => g x.val.1)
    (hg.comp measurable_subtype_coe.fst)
  have he (x : State n) : likelihood hn t B x * g x.val.1 = f x.val :=
    congrArg (· * g x.val.1) (density_end hn t _ (liftState_spec hn B))
  have hu : Measurable (fun y => ∫⁻ q, profile hn t 0 y q * f (shifted (0,0) y q)) :=
    ((profile_meas hn t 0 measurable_fst measurable_snd).mul
      (hf.comp (shifted_joint (0,0)))).lintegral_prod_right'
  rw [massFactor,mul_assoc,midBridge,h]
  change wrapped t b * (∫⁻ x, likelihood hn t B x * g x.val.1 ∂prior hn T) = _
  simp_rw [he]
  have h₀ : ∑ i, ((0,0) : Cover n).1 i = 0 := by simp
  rw [prior,startPoint,endpoint_identity hn (half_pos ht) (0,0) h₀ hf,← lintegral_const_mul _ hu]
  refine lintegral_congr fun y => ?_
  have hev (q) : f (shifted (0,0) y q) = density hn t (y,q) (b,0) * g (project y) := by
    simp only [shifted,zero_add,f]
    exact congrArg (· * g (project y)) (density_start hn t _ (liftState_spec hn (quotientPoint (y,q))))
  simp_rw [hev]
  exact spatial_reduce hn (half_pos ht) b y _

end Roots
end MaxwellNetwork
