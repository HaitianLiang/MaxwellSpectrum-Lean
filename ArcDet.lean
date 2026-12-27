import ArcTrig

/-! Quadratic angular estimate for the covariance determinant from its two-time sine formula. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


def ArcChange (φ ψ χ p : ℝ → ℝ) :=
  ∀ u ∈ unitTime, ψ u = φ u + p u ∧ χ u = φ u - p u

def arcEnergy (p : ℝ → ℝ) := 8*∫ u in unitTime, p u^2

theorem arc_energy_nn (p : ℝ → ℝ) : 0 ≤ arcEnergy p :=
  mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _)

theorem arc_det {φ ψ χ p : ℝ → ℝ} (hf : Continuous φ) (hg : Continuous ψ)
    (hh : Continuous χ) (hp : Continuous p) (h : ArcChange φ ψ χ p) :
    ArcPair (covariance φ).det (covariance ψ).det (covariance χ).det (arcEnergy p) := by
  let μ := (volume : Measure ℝ).restrict unitTime
  have h₁ : MeasurePreserving Prod.fst squareLaw μ :=
    ⟨measurable_fst,by change (μ.prod μ).map _ = _; rw [Measure.map_fst_prod]; simp [μ,unitTime,Real.volume_Icc]⟩
  have h₂ : MeasurePreserving Prod.snd squareLaw μ :=
    ⟨measurable_snd,by change (μ.prod μ).map _ = _; rw [Measure.map_snd_prod]; simp [μ,unitTime,Real.volume_Icc]⟩
  have hi : Integrable (fun u => p u^2) μ := (hp.pow 2).integrableOn_Icc
  have ha : Integrable (fun z => p z.1^2) squareLaw := (h₁.integrable_comp hi.aestronglyMeasurable).mpr hi
  have hb : Integrable (fun z => p z.2^2) squareLaw := (h₂.integrable_comp hi.aestronglyMeasurable).mpr hi
  have he : Integrable (fun z => 8*(p z.1^2+p z.2^2)) squareLaw := (ha.add hb).const_mul _
  have hx := arc_pair_integral (turn_int hf) (turn_int hg) (turn_int hh) he
    (Eventually.of_forall fun z => ⟨sq_nonneg _,sq_nonneg _,sq_nonneg _,by positivity⟩)
  have hm : ∀ᵐ u ∂μ, u ∈ unitTime := ae_restrict_mem measurableSet_Icc
  have hy := hx (by
    filter_upwards [h₁.quasiMeasurePreserving.ae hm,h₂.quasiMeasurePreserving.ae hm] with z hz hz'
    unfold Sew.turn
    rw [(h _ hz).1,(h _ hz').1,(h _ hz).2,(h _ hz').2,add_sub_add_comm,sub_sub_sub_comm]
    have hr := arc_trig 0 1 (φ z.2-φ z.1) (p z.2-p z.1)
    simp only [zero_mul,zero_add,one_mul] at hr
    exact hr.mono (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (by nlinarith [sq_nonneg (p z.2+p z.1)]))
  rw [turn_formula hf,turn_formula hg,turn_formula hh,integral_const_mul,integral_add ha hb,
    squareLaw,integral_fun_fst (fun u => p u^2),integral_fun_snd (fun u => p u^2)] at hy
  have hv := hy.mul (show 0 ≤ (1:ℝ)/2 by norm_num)
  simp only [measureReal_def,Measure.restrict_apply_univ,unitTime,Real.volume_Icc,sub_zero,
    ENNReal.ofReal_one,ENNReal.toReal_one,one_smul,← mul_assoc] at hv
  unfold arcEnergy unitTime
  convert hv using 1 <;> ring

end Roots
end MaxwellNetwork
