import PulseArc

/-! The normalized posterior integral as a sum over all winding sectors with exact, sector-dependent spatial profiles. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


def pulseMarg (hn : 3 ≤ n) (t : ℝ) (b : Coord n) (g : Full n → ℝ≥0∞) (y : Coord n) :=
  ∫⁻ q, pulsePair hn t b y q * g (quotientPoint (y,q))

theorem pulseMarg_meas (hn : 3 ≤ n) (t : ℝ) (b : Coord n)
    {g : Full n → ℝ≥0∞} (hg : Measurable g) : Measurable (pulseMarg hn t b g) :=
  ((pulsePair_meas hn t b).mul (hg.comp
    ((project_meas.comp measurable_fst).prodMk measurable_snd))).lintegral_prod_right'

def pulseEnd (hn : 3 ≤ n) (k : Shift n) := ray (originIndex hn) + shift k

theorem pulse_unfold (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t) (y : Coord n) (q : Space n) :
    wrapped t (ray (originIndex hn)) * posteriorWeight hn t (ray (originIndex hn)) y q =
      ∑' k, radial t (pulseEnd hn k-y) * pulsePair hn t (pulseEnd hn k) y q := by
  let b := ray (originIndex hn)
  simp only [posteriorWeight,density,refold,zero_sub,profile_even,← ENNReal.tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [pulsePair,pulseEnd,add_sub_assoc,div_eq_mul_inv]
  have h := ENNReal.mul_inv_cancel (wrapped_range ht b).1.ne' (wrapped_range ht b).2.ne
  conv_rhs => rw [← one_mul (radial t _ * _),← h]
  unfold b leg
  ac_rfl

theorem pulse_mix (hn : 3 ≤ n) {T : ℝ} (ht : 0 < T)
    {g : Full n → ℝ≥0∞} (hg : Measurable g) :
    windMass hn T * (∫⁻ z, g z.val ∂maxwellMeasure hn T) =
      ∑' k, radial (2*(T/2)) (pulseEnd hn k) *
        pulseCloud (T/2) (halfway (pulseEnd hn k)) (pulseMarg hn (T/2) (pulseEnd hn k) g) := by
  let t := T/2
  have hp : 0 < t := half_pos ht
  rw [windMass,massFactor,mul_assoc,spatial_bayes hn ht _ hg,
    ← lintegral_const_mul' _ _ (wrapped_range hp (ray (originIndex hn))).2.ne]
  have hm (k) : Measurable (fun y => radial t (pulseEnd hn k-y) *
      pulseMarg hn t (pulseEnd hn k) g y) :=
    ((radial_meas _).comp (measurable_const.sub measurable_id)).mul (pulseMarg_meas hn _ _ hg)
  have h (y : Coord n) :
      wrapped t (ray (originIndex hn)) *
        (∫⁻ q, posteriorWeight hn t (ray (originIndex hn)) y q * g (quotientPoint (y,q))) =
      ∑' k, radial t (pulseEnd hn k-y) * pulseMarg hn t (pulseEnd hn k) g y := by
    rw [← lintegral_const_mul' _ _ (wrapped_range hp (ray (originIndex hn))).2.ne]
    simp_rw [← mul_assoc,pulse_unfold hn hp]
    simp_rw [← ENNReal.tsum_mul_right,mul_assoc]
    have ha (k) : Measurable (fun q => radial t (pulseEnd hn k-y) *
        (pulsePair hn t (pulseEnd hn k) y q * g (quotientPoint (y,q)))) :=
      measurable_const.mul ((joint_apply (F := pulsePair hn _ _) (pulsePair_meas hn _ _)
        (measurable_const (a := y)) measurable_id).mul
        (hg.comp ((measurable_const (a := project y)).prodMk (measurable_id (α := Space n)))))
    rw [lintegral_tsum (fun k => (ha k).aemeasurable)]
    exact tsum_congr fun _ => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  refine (lintegral_congr (μ := angleLaw n t) h).trans ?_
  rw [lintegral_tsum (fun k => (hm k).aemeasurable)]
  refine tsum_congr fun k => ?_
  have hs : ∑ i, pulseEnd hn k i = 0 := by
    simp [pulseEnd,sum_add_distrib,ray_sum,shift_sum]
  exact completed_square hp hs (pulseMarg_meas hn _ _ hg)

end Roots
end MaxwellNetwork
