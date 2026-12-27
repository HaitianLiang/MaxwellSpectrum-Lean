import DiffOrbit

/-! A pointwise posterior on the zero-sum state space. The Bayes denominator is finite and strictly positive for every endpoint. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


def likelihood (hn : 3 ≤ n) (t : ℝ) (b : Full n) (x : State n) :=
  density hn t (liftState hn x.val) (liftState hn b)

theorem likelihood_joint (hn : 3 ≤ n) (t : ℝ) :
    Measurable (Function.uncurry (likelihood hn t)) :=
  joint_apply (F := density hn t) (density_joint hn t) ((liftState_meas hn).comp
      (measurable_subtype_coe.comp measurable_snd)) ((liftState_meas hn).comp measurable_fst)

theorem likelihood_meas (hn : 3 ≤ n) (t : ℝ) (b : Full n) :
    Measurable (likelihood hn t b) :=
  joint_apply (likelihood_joint hn t) measurable_const measurable_id

theorem likelihood_project (hn : 3 ≤ n) (t : ℝ) (x b : Cover n) (hx : ∑ i, x.1 i = 0) :
    likelihood hn t (quotientPoint b) ⟨quotientPoint x,hx⟩ = density hn t x b :=
  (density_start _ _ _ (liftState_spec hn _)).trans (density_end _ _ _ (liftState_spec hn _))

theorem walk_likelihood (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t) (x : State n)
    {f : Full n → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f z.val ∂walk hn t x) =
      ∫⁻ b, likelihood hn t (quotientPoint b) x * f (quotientPoint b) ∂reference n t := by
  have hx : ∑ i, (liftState hn x.val).1 i = 0 := by
    change totalAngle (quotientPoint (liftState hn x.val)).1 = 0
    rw [liftState_spec]
    exact x.property
  have he : (⟨quotientPoint (liftState hn x.val),hx⟩ : State n) = x :=
    Subtype.ext (liftState_spec _ _)
  have h := lifted_density hn ht (liftState hn x.val) hx hf
  rw [he] at h
  refine h.trans (lintegral_congr fun b => ?_)
  exact congrArg (· * f (quotientPoint b)) (density_end hn t _ (liftState_spec hn _)).symm

variable (m : Measure (State n)) [IsProbabilityMeasure m]

def evidence (hn : 3 ≤ n) (t : ℝ) (b : Full n) :=
  ∫⁻ x, likelihood hn t b x ∂m

theorem evidence_meas (hn : 3 ≤ n) (t : ℝ) : Measurable (evidence m hn t) :=
  (likelihood_joint hn t).lintegral_prod_right

theorem evidence_range (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t) (b : Full n) :
    0 < evidence m hn t b ∧ evidence m hn t b < ⊤ := by
  constructor
  · refine pos_iff_ne_zero.mpr fun h => ?_
    obtain ⟨x,hx⟩ := ((lintegral_eq_zero_iff (likelihood_meas hn t b)).mp h).exists
    exact (density_pos hn ht (liftState hn x.val) (liftState hn b)).ne' hx
  have h : evidence m hn t b ≤ ∫⁻ _x, upper t (liftState hn b).1 ∂m :=
    lintegral_mono fun x => density_bound hn ht (liftState hn x.val) (liftState hn b)
  rw [lintegral_const,measure_univ,mul_one] at h
  exact h.trans_lt (upper_finite ht _)

def posterior (hn : 3 ≤ n) (t : ℝ) : Kernel (Full n) (State n) where
  toFun b := m.withDensity (fun x => likelihood hn t b x / evidence m hn t b)
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simp_rw [withDensity_apply _ hs]
    have h : Measurable (fun z : Full n × State n =>
        likelihood hn t z.1 z.2 / evidence m hn t z.1) :=
      (likelihood_joint hn t).div ((evidence_meas m hn t).comp measurable_fst)
    exact h.lintegral_prod_right'

theorem posterior_probability (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t) :
    IsMarkovKernel (posterior m hn t) := by
  constructor
  intro b
  constructor
  change (m.withDensity (fun x => likelihood hn t b x / evidence m hn t b)) Set.univ = 1
  rw [withDensity_apply _ MeasurableSet.univ,setLIntegral_univ]
  simp only [div_eq_mul_inv]
  rw [lintegral_mul_const _ (likelihood_meas hn t b)]
  exact ENNReal.mul_inv_cancel (evidence_range m hn ht b).1.ne' (evidence_range m hn ht b).2.ne

theorem bayes_formula (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t) (b : Full n)
    {g : State n → ℝ≥0∞} (hg : Measurable g) :
    evidence m hn t b * (∫⁻ x, g x ∂posterior m hn t b) =
      ∫⁻ x, likelihood hn t b x * g x ∂m := by
  change evidence m hn t b * (∫⁻ x, g x ∂m.withDensity
    (fun x => likelihood hn t b x / evidence m hn t b)) = _
  have hm := (likelihood_meas hn t b).div (measurable_const (a := evidence m hn t b))
  rw [lintegral_withDensity_eq_lintegral_mul _ hm hg]
  simp only [Pi.mul_apply]
  rw [← lintegral_const_mul _ (hm.mul hg)]
  apply lintegral_congr
  intro x
  simp only [Pi.mul_apply,← mul_assoc]
  rw [ENNReal.mul_div_cancel (evidence_range m hn ht b).1.ne' (evidence_range m hn ht b).2.ne]

end Roots
end MaxwellNetwork
