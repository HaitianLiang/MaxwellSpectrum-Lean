import DriftCriterion

/-! The determinant Laplace transform contracts multiplicatively on independent half bridges. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (B : PinnedGaussian μ)

def pulseKernel (t a l u : ℝ) (ω : Ω) :=
  ENNReal.ofReal (exp (-u * (matrix t a l (B.path ω)).det))

theorem pulseKernel_meas (t a l u : ℝ) : Measurable (pulseKernel B t a l u) :=
  (measurable_const.mul (matrix_measurable B t a
    (measurable_const (a := l)) measurable_id).det).exp.ennreal_ofReal

def pulseLaplace (t a l u : ℝ) := ∫⁻ ω, pulseKernel B t a l u ω ∂μ

theorem pulse_track (t a l u : ℝ) :
    (∫⁻ w, ENNReal.ofReal (exp (-u * (matrix t a l (readAt w)).det))
      ∂μ.map (pathTrack B)) = pulseLaplace B t a l u := by
  have hp : Measurable (fun z : Track × ℝ => Sew.angle t a l (readAt z.1) z.2) :=
    (measurable_const.add (measurable_const.mul measurable_snd)).add
      (measurable_const.mul read_meas)
  have h (g : ℝ → ℝ) (hg : Measurable g) :
      Measurable (fun z => ∫ u in unitTime, g (Sew.angle t a l (readAt z) u)) :=
    (hg.comp hp).stronglyMeasurable.integral_prod_right'.measurable
  have hm : MeasSym (fun w => matrix t a l (readAt w)) :=
    ⟨h (fun x => cos x^2) (by fun_prop),h (fun x => sin x*cos x) (by fun_prop),
      h (fun x => sin x^2) (by fun_prop)⟩
  rw [lintegral_map (measurable_const.mul hm.det).exp.ennreal_ofReal (pathTrack_meas B)]
  refine lintegral_congr fun ω => ?_
  have hi (g : ℝ → ℝ) :
      (∫ u in unitTime, g (Sew.angle t a l (readAt (pathTrack B ω)) u)) =
        ∫ u in unitTime, g (Sew.angle t a l (B.path ω) u) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro s hs
    change g (a+l*s+√t*readAt (pathTrack B ω) s) = _
    rw [readAt,Set.projIcc_of_mem _ hs]; rfl
  unfold pulseKernel matrix covariance
  rw [hi (fun x => cos x^2),hi (fun x => sin x*cos x),hi (fun x => sin x^2)]

variable [IsProbabilityMeasure μ]

theorem pulse_join (hB : BridgeLaw B) (t a l : ℝ) {u : ℝ} (hu : 0 ≤ u)
    {p : ℝ≥0∞} (h : ∀ b m, pulseLaplace B (t/2) b m (u/2) ≤ p) :
    pulseLaplace B t a l u ≤ p^2 := by
  rw [← pulse_track B,← sewn_identical B hB,pulse_track]
  unfold pulseLaplace
  change (∫⁻ ω, pulseKernel (joined B) t a l u ω ∂midLaw.prod (μ.prod μ)) ≤ _
  rw [lintegral_prod _ (pulseKernel_meas (joined B) t a l u).aemeasurable]
  refine le_trans ?_ (show (∫⁻ _ : ℝ, p^2 ∂midLaw) ≤ p^2 by simp)
  apply lintegral_mono
  intro v
  let m := Sew.center t l v
  have h₁ := pulseKernel_meas B (t/2) a m (u/2)
  have h₂ := pulseKernel_meas B (t/2) (a+l) (m-l) (u/2)
  rw [sq]
  refine le_trans ?_ (mul_le_mul' (h a m) (h (a+l) (m-l)))
  rw [pulseLaplace,pulseLaplace,← lintegral_prod_mul h₁.aemeasurable h₂.aemeasurable]
  apply lintegral_mono
  intro z
  simp only [pulseKernel,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply exp_le_exp.mpr
  change -u * (matrix t a l (paste B (v,z))).det ≤ _
  rw [det_split]
  simp only [matrix,m]
  rw [mid_det (unit_trace (leg_continuous B _ _ _ z.1))
    (unit_trace (leg_continuous B _ _ _ z.2))]
  generalize covariance (Sew.angle _ _ _ (B.path z.1)) = M
  generalize covariance (Sew.angle _ _ _ (B.path z.2)) = N
  linarith only [mul_nonneg hu (add_nonneg (sq_nonneg (M.a-N.a)) (sq_nonneg (M.b-N.b)))]

end Roots
end MaxwellNetwork
