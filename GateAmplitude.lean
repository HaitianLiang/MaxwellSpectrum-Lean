import GateMatrix

/-! An integrable bound supplied by the long leg, including a collapsing partner. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
namespace Trial
open Pair
open Sew Sew.Regularity
open scoped ENNReal

open Pair.Rotating
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (B : PinnedGaussian μ)
    {t d : ℝ}

def jointAmp (t a l b r : ℝ) (z : Ω × Ω) :=
  amplitude (midM (matrix (t/2) a l (B.path z.1)) (matrix (t/2) b r (B.path z.2)))

def gateAvg (t a l b r : ℝ) := ∫ z, jointAmp B t a l b r z ∂μ.prod μ

omit [IsProbabilityMeasure μ] in
theorem joint_meas (t a l b r : ℝ) : Measurable (jointAmp B t a l b r) := by
  have h : MeasSym (fun z : Ω × Ω =>
      midM (matrix (t/2) a l (B.path z.1)) (matrix (t/2) b r (B.path z.2))) :=
    (matrix_measurable B _ _ measurable_const measurable_fst).middle
    (matrix_measurable B _ _ measurable_const measurable_snd)
  exact measurable_const.div (measurable_const.mul h.det.sqrt)

omit [IsProbabilityMeasure μ] in
theorem joint_nn (t a l b r : ℝ) (z : Ω × Ω) : 0 ≤ jointAmp B t a l b r z := by
  unfold jointAmp amplitude; positivity

omit [IsProbabilityMeasure μ] in
theorem turn_det (t a l : ℝ) (ω : Ω) : (matrix t a l (B.path ω)).det =
    (covariance (liftPath t l (B.path ω))).det := by
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [matrix,← turn_formula (leg_continuous B _ _ _ _),← turn_formula (lift_continuous (B.cont ω))]
  apply integral_congr_ae
  filter_upwards with y
  unfold Sew.turn Sew.angle liftPath
  congr 2
  ring

theorem joint_major (ht : 0 < t) (hu : t ≤ 1) (hd : |d-π/2| ≤ 1/16)
    (j : ℤ) (a b r : ℝ) :
    ∀ᵐ z ∂μ.prod μ, ‖jointAmp B t a (winding d j) b r z‖ ≤ 2*B.noise.major j z.1 := by
  have H : ∀ᵐ z ∂μ.prod μ, score (liftPath (t/2) (winding d j) (B.path z.1)) ≤
      B.noise.major j z.1 := Measure.quasiMeasurePreserving_fst.ae
        (B.noise.uniform_score (half_pos ht).le (by linarith) hd j)
  have G : ∀ᵐ z ∂μ.prod μ, good (matrix (t/2) a (winding d j) (B.path z.1)) :=
    Measure.quasiMeasurePreserving_fst.ae (matrix_good B (half_pos ht) _ _)
  filter_upwards [H,G] with z h g
  let M := matrix (t/2) a (winding d j) (B.path z.1)
  let N := matrix (t/2) b r (B.path z.2)
  have hm : 0 < M.det := g.2.2
  have hn : 0 ≤ N.det := det_nonneg (leg_continuous B _ _ _ _)
  have hs : M.det ≤ 2*(midM M N).det := by
    rw [mid_det (M := M) (N := N) (unit_trace (leg_continuous B _ _ _ _)) (unit_trace (leg_continuous B _ _ _ _))]
    linarith [sq_nonneg (M.a-N.a),sq_nonneg (M.b-N.b)]
  have hp : 0 < (midM M N).det := by linarith
  have hh : √M.det ≤ 2*√(midM M N).det := by
    refine (sqrt_le_sqrt (show M.det ≤ 2^2*(midM M N).det by linarith)).trans_eq ?_
    rw [sqrt_mul (by positivity),Real.sqrt_sq two_pos.le]
  rw [Real.norm_eq_abs,abs_of_nonneg (joint_nn B _ _ _ _ _ _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h two_pos.le)
  unfold score
  rw [← turn_det B _ a]
  change 1/(2*π*√(midM M N).det) ≤ 2*(1/(2*π*√M.det))
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hh pi_pos.le]

theorem major_pair (j : ℤ) :
    Integrable (fun z : Ω × Ω => 2*B.noise.major j z.1) (μ.prod μ) := by
  have h := B.noise.major_int j
  refine Integrable.const_mul ?_ _
  refine (integrable_prod_iff
    (h.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)).mpr ?_
  refine ⟨Eventually.of_forall fun x => integrable_const (B.noise.major j x),?_⟩
  simpa [Function.comp] using h.norm

theorem gate_avg_bound (ht : 0 < t) (hu : t ≤ 1) (hd : |d-π/2| ≤ 1/16)
    (j : ℤ) (a b r : ℝ) :
    ‖gateAvg B t a (winding d j) b r‖ ≤ 2*B.noise.ceiling j := by
  refine le_trans (norm_integral_le_of_norm_le (major_pair B j) (joint_major B ht hu hd j a b r)) ?_
  rw [integral_const_mul,integral_fun_fst]
  simp [Noise.ceiling]

theorem gate_overlap (ht : 0 < t) (hu : t ≤ 1) (hd : |d-π/2| ≤ 1/16)
    (j : ℤ) (a b r : ℝ) :
    overlapAvg B t a (winding d j) b r = ENNReal.ofReal (gateAvg B t a (winding d j) b r / t) := by
  have hi := (major_pair B j).mono' (joint_meas B _ _ _ _ _).aestronglyMeasurable
    (joint_major B ht hu hd j a b r)
  rw [gateAvg,← integral_div,ofReal_integral_eq_lintegral_ofReal (hi.div_const t)
    (Eventually.of_forall fun z => div_nonneg (joint_nn B _ _ _ _ _ z) ht.le)]
  rfl

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
  {T a D b r : ι → ℝ} {α δ β : ℝ}

theorem gate_avg_limit (ht : Tendsto T l (𝓝[>] 0)) (ha : Tendsto a l (𝓝 α))
    (hd : Tendsto D l (𝓝 (π/2))) (hb : Tendsto b l (𝓝 β)) (hr : Tendsto r l (𝓝 0))
    (hα : axis α) (hβ : axis β) (j : ℤ) (hj : criticalLift (winding (π/2) j)) :
    Tendsto (fun i => gateAvg B (T i) (a i) (winding (D i) j) (b i) (r i)) l (𝓝 (prK/2)) := by
  obtain ⟨ht',ht₀⟩ := tendsto_nhdsWithin_iff.mp ht
  have hh := ht'.div_const 2
  rw [zero_div] at hh
  have h : Tendsto (fun i => gateAvg B (T i) (a i) (winding (D i) j) (b i) (r i)) l
      (𝓝 (∫ _ : Ω × Ω, prK/2 ∂μ.prod μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall fun _ => (joint_meas B _ _ _ _ _).aestronglyMeasurable) ?_
      (major_pair B j) (Eventually.of_forall fun z => amp_convergence hh ha
        (hd.add_const (j*π)) hb hr hα hβ hj (B.cont z.1) (B.cont z.2))
    filter_upwards [ht₀,ht'.eventually (gt_mem_nhds zero_lt_one),close_angle hd]
      with i hi hu hdi
    exact joint_major B hi hu.le hdi j _ _ _
  simpa using h

end Trial
end Lift
end Vision
end BridgeSpectrum
