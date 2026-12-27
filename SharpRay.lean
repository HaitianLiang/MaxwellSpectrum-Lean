import SharpTrial

/-! A sharp finite-time Rayleigh comparison with the effective two-state rate. -/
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

variable {K : Kernel Pose} (p : Parameters K)

theorem exact_plateau_var (u : Lp ℝ 2 p.law) (h : Plateau p u) :
    Pair.variance p.data.m p.data.n ≤ integratedVariance u + p.law.real layer := by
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
  have hl : 0 ≤ c := div_nonneg (integral_nonneg_of_ae (h.mono fun _ hz => hz.1.1)) measureReal_nonneg
  have hu : c ≤ 1 := by
    have hi := integral_mono_ae ((Lp.memLp u).integrable (by norm_num)) (integrable_const (1:ℝ))
      (h.mono fun _ hz => hz.1.2)
    simpa [c] using hi
  have hle : g+f ≤ᵐ[p.law] v+w := by
    filter_upwards [h] with z hz
    simp only [Pi.add_apply,g,f,v,w]
    by_cases hl : z ∈ layer
    · rw [indicator_of_mem hl]
      by_cases hs : z ∈ S
      · rw [indicator_of_mem hs,indicator_of_not_mem (show z ∉ Sᶜ from fun he => he hs)]
        nlinarith [sq_nonneg (u z-c)]
      · rw [indicator_of_not_mem hs,indicator_of_mem (mem_compl hs)]
        nlinarith [sq_nonneg (u z-c)]
    · rw [indicator_of_not_mem hl]
      have he : u z = Sᶜ.indicator (fun _ => (1:ℝ)) z := hz.2 hl
      rw [he]
      by_cases hs : z ∈ S
      · simp only [indicator_of_mem hs,indicator_of_not_mem (show z ∉ Sᶜ from fun he => he hs)]
        nlinarith [sq_nonneg c]
      · simp only [indicator_of_not_mem hs,indicator_of_mem (mem_compl hs)]
        nlinarith [sq_nonneg (1-c)]
  have hi := integral_mono_ae (hg.add hf) (hv.add hw) hle
  rw [integral_add' hg hf,integral_add' hv hw] at hi
  unfold g f w at hi
  rw [integral_indicator hm,integral_indicator hm.compl,integral_indicator layer_measurable,
    setIntegral_const,setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_one] at hi
  exact (indicator_variance p c).trans hi

theorem rate_variance : p.data.graphRate * Pair.variance p.data.m p.data.n = p.data.gate := by
  have := p.data.m0
  have := p.data.n0
  have e : (1/p.data.m+1/p.data.n)*Pair.variance p.data.m p.data.n = 1 := by
    unfold Pair.variance; field_simp; ring
  rw [Data.graphRate,Pair.rate,mul_assoc,e,mul_one]

theorem sharp_ray {hvol : K.vol = (volume : Measure Pose).restrict fundamental}
    {hK : SmoothKernel K} {δ : ℝ} (hδ : 0 < δ) (he : scaleError p ^ 2 < 1)
    (h : trialAt hvol hK p (1+δ)) :
    let A := frame hvol hK p
    0 ≤ gap A.evaluation A.derivative ∧
      gap A.evaluation A.derivative ≤ p.data.graphRate * ((1+δ)/(1-scaleError p^2)) := by
  obtain ⟨u,hu,hE⟩ := h
  let A := frame hvol hK p
  let V := Pair.variance p.data.m p.data.n
  have hp : 0 < V := var_pos p
  have hv := exact_plateau_var p _ hu
  rw [mass_eq] at hv
  have hs := sub_pos.mpr he
  have hl : (1-scaleError p^2)*V ≤ integratedVariance (A.evaluation u) := by
    unfold V A; linarith only [hv]
  have hv' := (mul_pos hs hp).trans_le hl
  have hq : horizontal A.derivative u / integratedVariance (A.evaluation u) ∈
      quotients A.evaluation A.derivative := ⟨u,hv',rfl⟩
  have hn : ∀ r ∈ quotients A.evaluation A.derivative, 0 ≤ r := by
    rintro r ⟨v,hv,rfl⟩
    exact div_nonneg (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _) hv.le
  refine ⟨le_csInf ⟨_,hq⟩ hn,(csInf_le (show BddBelow (quotients A.evaluation A.derivative)
    from ⟨0,hn⟩) hq).trans ((div_le_iff₀ hv').mpr ?_)⟩
  have eq : horizontal A.derivative u = ∑ i, ‖A.derivative i u‖^2 :=
    Finset.sum_congr rfl fun i _ => (l2_square _).symm
  rw [eq]
  have hr := p.data.rate_positive
  refine hE.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hl
    (show 0 ≤ p.data.graphRate * ((1+δ)/(1-scaleError p^2)) by positivity)))
  rw [← rate_variance]
  apply le_of_eq
  rw [← mul_assoc _ (1-scaleError p^2),mul_assoc p.data.graphRate _ (1-scaleError p^2),
      div_mul_cancel₀ _ hs.ne']
  unfold V; ring

end Trial
end Lift
end Vision
end BridgeSpectrum
