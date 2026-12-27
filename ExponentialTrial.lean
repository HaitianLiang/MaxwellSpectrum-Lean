import TrialGap

/-! A Rayleigh estimate with a local transition layer and a fixed outside plateau. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology ContDiff
namespace BridgeSpectrum
namespace Vision
namespace Lift
namespace Trial
open Pair

variable {K : Kernel Pose} (p : Parameters K)
theorem ray_thin {hvol : K.vol = (volume : Measure Pose).restrict fundamental}
    {hK : SmoothKernel K} {u : (frame hvol hK p).domain}
    (h : Plateau p ((frame hvol hK p).evaluation u))
    (he : scaleError p ^ 2 ≤ 1/4) {M : ℝ} (hm : 0 ≤ M)
    {r : ℝ} (hb : (∑ i, ‖(frame hvol hK p).derivative i u‖^2) ≤ M * p.law.real (thin r)) :
    let A := frame hvol hK p
    0 ≤ gap A.evaluation A.derivative ∧ gap A.evaluation A.derivative ≤ (4*M*p.law.real (thin r))/Pair.variance p.data.m p.data.n := by
  let A := frame hvol hK p
  have hp := var_pos p
  have hv := plateau_var p _ h
  rw [mass_eq] at hv
  have hl : Pair.variance p.data.m p.data.n / 4 ≤ integratedVariance (A.evaluation u) := by
    linarith only [hv,mul_le_mul_of_nonneg_right he hp.le]
  have hu : 0 < integratedVariance (A.evaluation u) := lt_of_lt_of_le (by positivity) hl
  have hq : horizontal A.derivative u / integratedVariance (A.evaluation u) ∈
      quotients A.evaluation A.derivative := ⟨u,hu,rfl⟩
  have hn : ∀ r ∈ quotients A.evaluation A.derivative, 0 ≤ r := by
    rintro r ⟨v,hv,rfl⟩
    exact div_nonneg (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _) hv.le
  refine ⟨le_csInf ⟨_,hq⟩ hn,(csInf_le (show BddBelow (quotients A.evaluation A.derivative)
    from ⟨0,hn⟩) hq).trans ((div_le_iff₀ hu).mpr ?_)⟩
  have eq : horizontal A.derivative u = ∑ i, ‖A.derivative i u‖^2 :=
    Finset.sum_congr rfl fun i _ => (l2_square _).symm
  rw [eq]
  apply hb.trans
  rw [div_mul_eq_mul_div,le_div_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ 4*M*p.law.real (thin r)
    from mul_nonneg (by positivity) measureReal_nonneg)]


end Trial
end Lift
end Vision
end BridgeSpectrum

