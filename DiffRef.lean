import DiffDensity

/-! The periodized density integrates to the law of the explicit one-step experiment. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


theorem quotient_meas : Measurable (quotientPoint (n := n)) :=
  (project_meas.comp measurable_fst).prodMk measurable_snd

def observed (hn : 3 ≤ n) (t : ℝ) (x : Cover n) (f : Full n → ℝ≥0∞) (d : Coord n) :=
  ∫⁻ q, profile hn t x.1 d q * f (shifted x d q)

theorem observed_meas (hn : 3 ≤ n) (t : ℝ) (x : Cover n) {f : Full n → ℝ≥0∞}
    (hf : Measurable f) : Measurable (observed hn t x f) :=
  ((profile_meas hn t x.1 measurable_fst measurable_snd).mul
    (hf.comp (shifted_joint x))).lintegral_prod_right'

theorem observed_leg (hn : 3 ≤ n) (t : ℝ) (x : Cover n) (f : Full n → ℝ≥0∞)
    (b : Coord n) (k : Shift n) :
    observed hn t x f (leg x.1 b k) =
      ∫⁻ q, profile hn t x.1 (leg x.1 b k) (q-x.2) * f (project b,q) := by
  rw [← lintegral_add_left_eq_self (fun q =>
    profile hn t x.1 (leg x.1 b k) (q-x.2) * f (project b,q)) x.2]
  unfold observed
  apply lintegral_congr
  intro q
  simp only [shifted,leg_project,add_sub_cancel_left]

theorem refold_spatial (hn : 3 ≤ n) (t : ℝ) (x : Cover n) {f : Full n → ℝ≥0∞}
    (hf : Measurable f) (b : Coord n) :
    refold t x.1 (observed hn t x f) b =
      ∫⁻ q, density hn t x (b,q) * f (project b,q) := by
  let F := fun k : Shift n => fun q => profile hn t x.1 (leg x.1 b k) (q-x.2) * f (project b,q)
  have hm (k) : Measurable (F k) :=
    (profile_meas hn t _ measurable_const (measurable_id.sub_const _)).mul
      (hf.comp (measurable_const.prodMk measurable_id))
  calc
    _ = ∑' k : Shift n, ∫⁻ q, radial t (leg x.1 b k) *
        (F k q * (wrapped t b)⁻¹) := by
      unfold refold
      refine tsum_congr fun k => ?_
      rw [observed_leg,lintegral_const_mul _ ((hm k).mul_const _),lintegral_mul_const _ (hm k),
        div_eq_mul_inv]
    _ = _ := by
      rw [← lintegral_tsum (fun k => (measurable_const.mul ((hm k).mul_const _)).aemeasurable)]
      refine lintegral_congr fun q => ?_
      unfold density refold
      rw [← ENNReal.tsum_mul_right]
      refine tsum_congr fun k => ?_
      unfold F
      rw [div_eq_mul_inv]
      ac_rfl

def reference (n : ℕ) (t : ℝ) : Measure (Cover n) := (angleLaw n t).prod volume

instance reference_sigma (n : ℕ) (t : ℝ) : SigmaFinite (reference n t) := by
  exact Measure.prod.instSigmaFinite (μ := angleLaw n t) (ν := (volume : Measure (Space n)))

theorem lifted_density (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t)
    (x : Cover n) (hx : ∑ i, x.1 i = 0) {f : Full n → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f z.val ∂walk hn t ⟨quotientPoint x,hx⟩) =
      ∫⁻ b, density hn t x b * f (quotientPoint b) ∂reference n t := by
  have hm : Measurable (fun b => density hn t x b * f (quotientPoint b)) :=
    (joint_apply (density_joint hn t) measurable_const measurable_id).mul (hf.comp quotient_meas)
  rw [endpoint_identity hn ht x hx hf]
  change (∫⁻ d, observed hn t x f d ∂angleLaw n t) = _
  rw [← refold_identity ht hx (observed_meas hn t x hf),reference,
    lintegral_prod (fun b => density hn t x b * f (quotientPoint b)) hm.aemeasurable]
  exact lintegral_congr (refold_spatial hn t x hf)

end Roots
end MaxwellNetwork
