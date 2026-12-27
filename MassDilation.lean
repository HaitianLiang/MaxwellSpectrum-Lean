import MassShrink

/-! A weighted change of spatial scale under the normalized pinned law. Arbitrary test functions may also depend on the angular coordinate. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


def posteriorWeight (hn : 3 ≤ n) (t : ℝ) (b y : Coord n) (q : Space n) :=
  profile hn t 0 y q * density hn t (y,q) (b,0)

theorem spatial_bayes (hn : 3 ≤ n) {T : ℝ} (ht : 0 < T) (i : Fin n)
    {g : Full n → ℝ≥0∞} (hg : Measurable g) :
    evidence (prior hn T) hn (T/2) (quotientPoint (ray i,0)) *
      (∫⁻ x, g x.val ∂maxwellMeasure hn T) =
    ∫⁻ y, ∫⁻ q, posteriorWeight hn (T/2) (ray i) y q * g (quotientPoint (y,q))
      ∂volume ∂angleLaw n (T/2) := by
  let b := ray i
  let t := T/2
  let B := quotientPoint (b,(0:Space n))
  let f := fun z : Full n => density hn t (liftState hn z) (b,0) * g z
  have hf : Measurable f :=
    (joint_apply (density_joint hn _) (liftState_meas hn) measurable_const).mul hg
  have h := bayes_formula (prior hn T) hn (half_pos ht) B (g := fun x => g x.val)
    (hg.comp measurable_subtype_coe)
  have he (x : State n) : likelihood hn t B x * g x.val = f x.val :=
    congrArg (· * g x.val) (density_end hn t _ (liftState_spec hn B))
  rw [← maxwell_same hn T i,midBridge,h]
  change (∫⁻ x, likelihood hn t B x * g x.val ∂prior hn T) = _
  simp_rw [he]
  have h₀ : ∑ i, ((0,0) : Cover n).1 i = 0 := by simp
  rw [prior,startPoint,endpoint_identity hn (half_pos ht) (0,0) h₀ hf]
  refine lintegral_congr fun y => lintegral_congr fun q => ?_
  have hev : f (shifted (0,0) y q) = density hn t (y,q) (b,0) * g (quotientPoint (y,q)) := by
    simp only [shifted,zero_add,f]
    exact congrArg (· * g (quotientPoint (y,q))) (density_start hn t _ (liftState_spec hn (quotientPoint (y,q))))
  rw [hev,← mul_assoc]
  rfl

def shrinkPoint (a : ℝ) (z : Full n) : Full n := (z.1,a • z.2)

theorem dilation_law (hn : 3 ≤ n) {T a : ℝ} (ht : 0 < T) (hp : 0 < a) (ha : a ≤ 1)
    {g : Full n → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ z, tiltSpace (T/2) a z.val.2 ^ 2 * g (shrinkPoint a z.val) ∂maxwellMeasure hn T) ≤
      ENNReal.ofReal ((a^spatialDim n)⁻¹) * (∫⁻ z, g z.val ∂maxwellMeasure hn T) := by
  let i := originIndex hn
  let D := evidence (prior hn T) hn (T/2) (quotientPoint (ray i,0))
  let C := ENNReal.ofReal ((a^spatialDim n)⁻¹)
  have hD : 0 < D ∧ D < ⊤ := evidence_range _ hn (half_pos ht) _
  have hm : Measurable (fun z : Full n => tiltSpace (T/2) a z.2 ^ 2 * g (shrinkPoint a z)) := by
    have h : Measurable (shrinkPoint (n := n) a) := measurable_fst.prodMk (measurable_const.smul measurable_snd)
    refine Measurable.mul ?_ (hg.comp h)
    unfold tiltSpace spatialSq pointSq
    fun_prop
  suffices h : D * (∫⁻ z, tiltSpace (T/2) a z.val.2 ^ 2 * g (shrinkPoint a z.val) ∂maxwellMeasure hn T)
      ≤ D * (C * ∫⁻ z, g z.val ∂maxwellMeasure hn T) by
    have h' := mul_le_mul_left' h D⁻¹
    rw [← mul_assoc,← mul_assoc,ENNReal.inv_mul_cancel hD.1.ne' hD.2.ne,one_mul,one_mul] at h'
    exact h'
  unfold D
  rw [mul_left_comm _ C,spatial_bayes hn ht i hm,spatial_bayes hn ht i hg,
    ← lintegral_const_mul' _ _ (show C ≠ ⊤ from ENNReal.ofReal_ne_top)]
  apply lintegral_mono
  intro y
  let F := fun q : Space n => posteriorWeight hn (T/2) (ray i) y q * g (quotientPoint (y,q))
  have hf : Measurable F :=
    ((profile_meas hn _ 0 measurable_const measurable_id).mul
      (joint_apply (density_joint hn _) (measurable_const.prodMk measurable_id) measurable_const)).mul
        (hg.comp ((measurable_const (a := project y)).prodMk measurable_id))
  have hsc : (∫⁻ q : Space n, F (a • q)) = C * ∫⁻ q, F q := by
    rw [← lintegral_map hf (show Measurable (fun q : Space n => a • q) by fun_prop),
      Measure.map_addHaar_smul volume hp.ne',lintegral_smul_measure,abs_of_pos (by positivity)]
    rfl
  refine le_trans ?_ hsc.le
  refine lintegral_mono fun q => ?_
  have hh : a^2 ≤ 1 := by nlinarith
  have h₁ := shrink_profile hn (half_pos ht) hh 0 y q
  have h₂ := shrink_density hn (half_pos ht) hh y (ray i) q
  refine le_trans (le_of_eq ?_) (mul_le_mul_right' (mul_le_mul' h₁ h₂) (g (quotientPoint (y,a • q))))
  simp only [shrinkPoint,quotientPoint,posteriorWeight,sq]
  ac_rfl

end Roots
end MaxwellNetwork
