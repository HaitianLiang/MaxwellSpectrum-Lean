import PlateauTrial
import RegularLimit

/-! Unconditional Rayleigh bound from the two sectors and an angular layer. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology ContDiff
namespace BridgeSpectrum
namespace Vision
namespace Lift
namespace Trial
open Pair

variable {K : Kernel Pose} (p : Parameters K)

theorem var_pos : 0 < Pair.variance p.data.m p.data.n := by
  have := p.data.m0
  have := p.data.n0
  unfold Pair.variance
  positivity

theorem mass_eq : p.law.real layer = scaleError p ^ 2 * Pair.variance p.data.m p.data.n := by
  rw [scaleError,sq_sqrt (div_nonneg measureReal_nonneg (var_pos p).le),div_mul_cancel₀ _ (var_pos p).ne']

theorem indicator_variance (c : ℝ) :
    Pair.variance p.data.m p.data.n ≤ p.data.m*c^2+p.data.n*(1-c)^2 := by
  have hm := p.data.m0
  have hn := p.data.n0
  unfold Pair.variance
  rw [div_le_iff₀ (by positivity)]
  linarith only [sq_nonneg ((p.data.m+p.data.n)*c-p.data.n)]

theorem plateau_var (u : Lp ℝ 2 p.law) (h : Plateau p u) :
    Pair.variance p.data.m p.data.n ≤ 2*integratedVariance u + 2*p.law.real layer := by
  let c := (∫ y, u y ∂p.law)/p.law.real univ
  let S := sectorPlus p.angle
  have hm : MeasurableSet S := sector_measurable _
  let g := S.indicator (fun _ => c^2)
  let f := Sᶜ.indicator (fun _ => (1-c)^2)
  let v := fun z => (u z - c)^2
  let w := layer.indicator (fun _ => (1:ℝ))
  have hg : Integrable g p.law := (integrable_const _).indicator hm
  have hf : Integrable f p.law := (integrable_const _).indicator hm.compl
  have hv : Integrable v p.law := ((Lp.memLp u).sub (memLp_const c)).integrable_sq
  have hw : Integrable w p.law := (integrable_const _).indicator layer_measurable
  have hle : g+f ≤ᵐ[p.law] (fun x => 2*v x)+(fun x => 2*w x) := by
    filter_upwards [h] with z hz
    simp only [Pi.add_apply,g,f,v,w]
    by_cases hl : z ∈ layer
    · rw [indicator_of_mem hl]
      have hu := hz.1
      by_cases hs : z ∈ S
      · rw [indicator_of_mem hs,indicator_of_not_mem (show z ∉ Sᶜ from fun he => he hs)]
        nlinarith [hu.1,hu.2,sq_nonneg (2*u z-c)]
      · rw [indicator_of_not_mem hs,indicator_of_mem (mem_compl hs)]
        nlinarith [hu.1,hu.2,sq_nonneg (2*u z-c-1)]
    · rw [indicator_of_not_mem hl]
      have he : u z = Sᶜ.indicator (fun _ => (1:ℝ)) z := hz.2 hl
      rw [he]
      by_cases hs : z ∈ S
      · simp only [indicator_of_mem hs,indicator_of_not_mem (show z ∉ Sᶜ from fun he => he hs)]
        nlinarith [sq_nonneg c]
      · simp only [indicator_of_not_mem hs,indicator_of_mem (mem_compl hs)]
        nlinarith [sq_nonneg (1-c)]
  have hi := integral_mono_ae (hg.add hf) ((hv.const_mul 2).add (hw.const_mul 2)) hle
  rw [integral_add' hg hf,integral_add' (hv.const_mul _) (hw.const_mul _),integral_const_mul,integral_const_mul] at hi
  unfold g f w at hi
  rw [integral_indicator hm,integral_indicator hm.compl,integral_indicator layer_measurable,
    setIntegral_const,setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_one] at hi
  exact (indicator_variance p c).trans hi

theorem ray {hvol : K.vol = (volume : Measure Pose).restrict fundamental}
    {hK : SmoothKernel K} {u : (frame hvol hK p).domain}
    (h : Plateau p ((frame hvol hK p).evaluation u))
    (he : scaleError p ^ 2 ≤ 1/4) {M : ℝ} (hm : 0 ≤ M)
    (hb : (∑ i, ‖(frame hvol hK p).derivative i u‖^2) ≤ M * p.law.real layer) :
    let A := frame hvol hK p
    0 ≤ gap A.evaluation A.derivative ∧ gap A.evaluation A.derivative ≤ 4*M*scaleError p^2 := by
  let A := frame hvol hK p
  have hp := var_pos p
  have hv := plateau_var p _ h
  rw [mass_eq] at hv hb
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
  linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ 4*M*scaleError p^2 by positivity)]

end Trial
end Lift
end Vision
end BridgeSpectrum

