import PeriodFee

/-! Realize the optimized smooth profiles in the graph closure and control their total energy. -/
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

open scoped ContDiff
variable {C t r R : ℝ} (g : Shape C)

def smoothGate (t r : ℝ) (z : Pose) := g.f (phase t r z.2.2)

theorem phaseSlope_cont (t r : ℝ) : Continuous (phaseSlope g t r) :=
  (g.smooth.continuous_deriv (by simp)).comp (phase_smooth t r).continuous

theorem slope_bound : ∃ L : ℝ, 0 ≤ L ∧ ∀ x, ‖deriv g.f x‖ ≤ L := by
  obtain ⟨L,hL⟩ := (isCompact_Icc (a := -g.N) (b := g.N)).exists_bound_of_continuousOn
    (g.smooth.continuous_deriv (by simp)).continuousOn
  refine ⟨max L 0,le_max_right _ _,fun x => ?_⟩
  rcases le_total g.N |x| with h|h
  · rw [g.flat x h,norm_zero]; exact le_max_right _ _
  · exact (hL _ (abs_le.mp h)).trans (le_max_left _ _)

theorem smooth_gate_deriv (ht : 0 < t) (r : ℝ) (z : Pose) (i : Fin 2) :
    differentiate i (smoothGate g t r) z =
    phaseSlope g t r z.2.2 * ((-cos (2*z.2.2+t*r)/t) * θL (direction i z)) := by
  have hs := g.smooth.differentiable (by simp) (phase t r (θL z))
  have he := hs.hasDerivAt.comp_hasFDerivAt z
    ((phase_deriv ht r (θL z)).comp_hasFDerivAt z θL.hasFDerivAt)
  change fderiv ℝ (g.f ∘ (phase t r ∘ θL)) z _ = _
  rw [he.fderiv]; rfl

theorem gradient_cap (ht : 0 < t) (r : ℝ) (z : Pose) (i : Fin 2) :
    ‖differentiate i (smoothGate g t r) z‖ ≤ ‖phaseSlope g t r z.2.2‖ / t := by
  have hθ : ‖θL (direction i z)‖ ≤ 1 := by fin_cases i <;> simp [θL,direction]
  rw [smooth_gate_deriv g ht,norm_mul,norm_mul,norm_div,norm_neg,Real.norm_of_nonneg ht.le]
  have hc : ‖cos (2*z.2.2+t*r)‖ / t * ‖θL (direction i z)‖ ≤ 1/t :=
    (mul_le_of_le_one_right (by positivity) hθ).trans
      (div_le_div_of_nonneg_right (by rw [Real.norm_eq_abs]; exact abs_cos_le_one _) ht.le)
  exact (mul_le_mul_of_nonneg_left hc (norm_nonneg _)).trans_eq (by ring)

def optimized (ht : 0 < t) (r : ℝ) : Test where
  f := smoothGate g t r
  smoothness := g.smooth.comp ((phase_smooth t r).comp (contDiff_snd.comp contDiff_snd))
  periodic := by intro z; simp [smoothGate,translate,phase_period]
  unit := fun _ => g.range _
  bound := by
    obtain ⟨L,_,hL⟩ := slope_bound g
    exact ⟨L/t,fun i z => (gradient_cap g ht r z i).trans (div_le_div_of_nonneg_right (hL _) ht.le)⟩

variable {K : Kernel Pose} (p : Parameters K)

def trialCost := ∫ z, (phaseSlope g p.T p.tilt z.2.2)^2 ∂p.law

theorem trial_closed (hvol : K.vol = (volume : Measure Pose).restrict fundamental)
    (hK : SmoothKernel K) (hr : |p.tilt| ≤ R) (hs : 2*p.T*(g.N+R) ≤ 1/2)
    (hp : |p.angle-π/2| ≤ 1/4) :
    let F := frame hvol hK p
    ∃ u : F.domain, Plateau p (F.evaluation u) ∧
      p.T^2 * (∑ i, ‖F.derivative i u‖^2) ≤ trialCost g p := by
  let w := optimized g p.time p.tilt
  obtain ⟨u,hv,hd⟩ := w.closed (p.regular hvol hK)
  let A := frame hvol hK p
  refine ⟨u,?_,?_⟩
  · filter_upwards [hv,support_law hvol p] with z hz hmem
    change A.evaluation u z = w.f z at hz
    rw [hz]
    exact ⟨w.unit _, fun ho => (phase_match g p.time hr hs ho).trans
      (match_sector (by norm_num) le_rfl hp hmem ho)⟩
  have he : A.derivative 0 u = 0 := by
    apply Lp.ext
    refine ((hd 0).trans ?_).trans (Lp.coeFn_zero ℝ 2 p.law).symm
    filter_upwards with z
    change differentiate 0 (smoothGate g p.T p.tilt) z = 0
    rw [smooth_gate_deriv g p.time,show θL (direction 0 z) = 0 by simp [θL,direction],mul_zero,mul_zero]
  rw [Fin.sum_univ_two,he,norm_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0),zero_add,l2_square,
    ← integral_const_mul]
  have hi : Integrable (fun z : Pose => (phaseSlope g p.T p.tilt z.2.2)^2) p.law := by
    obtain ⟨L,_,hL⟩ := slope_bound g
    exact (integrable_const (L^2)).mono'
      (((phaseSlope_cont g _ _).comp (continuous_snd.comp continuous_snd)).pow 2).aestronglyMeasurable
      (Eventually.of_forall fun z => by
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hL _) _)
  refine integral_mono_of_nonneg (Eventually.of_forall fun z => mul_nonneg (sq_nonneg _) (sq_nonneg _)) hi ?_
  filter_upwards [hd 1] with z hz
  change A.derivative 1 u z = differentiate 1 (smoothGate g p.T p.tilt) z at hz
  change p.T^2 * (A.derivative 1 u z)^2 ≤ _
  rw [hz,← mul_pow,← sq_abs,abs_mul,abs_of_pos p.time,← sq_abs (phaseSlope _ _ _ _)]
  have h := gradient_cap g p.time p.tilt z 1
  rw [Real.norm_eq_abs,Real.norm_eq_abs,le_div_iff₀ p.time,mul_comm] at h
  exact pow_le_pow_left₀ (mul_nonneg p.time.le (abs_nonneg _)) h _

end Trial
end Lift
end Vision
end BridgeSpectrum
