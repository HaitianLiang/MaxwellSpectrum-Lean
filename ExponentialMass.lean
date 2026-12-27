import ThinMass

/-! Every strictly subcritical exponential tilt annihilates a suitably narrow fixed transition layer. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology ContDiff
namespace BridgeSpectrum
namespace Vision
namespace Lift
namespace Trial
open Pair

open Sew Sew.Regularity

theorem choose_angle {b : ℝ} (hb : b < π^2/8) :
    ∃ c : ℝ, 0 < c ∧ c < π/2 ∧ b < c^2 - (π/2)^2/2 := by
  have h : max 0 (b+π^2/8) < (π/2)^2 := max_lt (by positivity) (by linarith)
  obtain ⟨u,hu,hv⟩ := exists_between h
  have hp := lt_of_le_of_lt (le_max_left _ _) hu
  have hq := lt_of_le_of_lt (le_max_right _ _) hu
  refine ⟨√u, sqrt_pos.mpr hp, (sqrt_lt' (by positivity)).mpr hv,?_⟩
  rw [sq_sqrt hp.le]; linarith

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (B : PinnedGaussian μ) [IsProbabilityMeasure μ]
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {ρ b : ℝ}
    {h : Twice B} (p : ι → Parameters (explicitKernel B h))

theorem small_layer (hB : BridgeLaw B) (hb : b < π^2/8)
    (ht : Tendsto (fun i => (p i).T) l (𝓝[>] 0)) (hr : Tendsto (fun i => (p i).tilt) l (𝓝 ρ)) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1/2 ∧
      Tendsto (fun i => exp (b/(p i).T) * (p i).law.real (thin r)) l (𝓝 0) := by
  obtain ⟨c,hc,hc',hlimit⟩ := choose_angle hb
  obtain ⟨u,hu,hu'⟩ := exists_between hlimit
  have hcos := cos_pos_of_mem_Ioo (show c ∈ Ioo (-(π/2)) (π/2) from ⟨by linarith,hc'⟩)
  let r := cos c ^ 2/2
  refine ⟨r,by unfold r; positivity, by unfold r; linarith [Real.cos_sq_le_one c],?_⟩
  have hd : Tendsto (fun i => (p i).angle) l (𝓝 (π/2)) := angle_limit ht hr
  have hdc := ((continuous_cos.tendsto _).comp hd).abs
  rw [Real.cos_pi_div_two,abs_zero] at hdc
  have he := (((hd.pow 2).div_const 2).const_sub (c^2)).eventually (lt_mem_nhds hu')
  have hdec := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1:ℝ)
    (u-b) (sub_pos.mpr hu)).comp (tendsto_inv_nhdsGT_zero.comp ht)
  have D := disintegration B (K := explicitKernel B h) rfl (represents_explicit B h)
  have hn := (occupation D ht hr).1
  have hpos : 0 < (1+exp (-π*ρ))*Pair.prW := mul_pos (by positivity) Pair.prW_pos
  have hnorm : ∀ i, 0 < normalization (p i) := by
    intro i
    have ht' := (p i).time
    let K := explicitKernel B h
    have hv : 0 < (K.normalizer (p i).T origin (target (p i).angle)).toReal :=
      ENNReal.toReal_pos (K.norm_pos ht' _ _) (K.norm_finite ht' _ _)
    unfold normalization gaussian
    exact div_pos (mul_pos (by positivity) hv) (by positivity)
  have htop := (hdec.const_mul (amplitudeCost c)).div hn hpos.ne'
  simp only [Function.comp_def, Real.rpow_one, mul_zero, zero_div] at htop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
    (Eventually.of_forall (fun i => mul_nonneg (exp_pos _).le measureReal_nonneg)) ?_
  filter_upwards [he,hdc.eventually (gt_mem_nhds (by positivity : 0 < cos c^2/4)),
    (tendsto_nhdsWithin_iff.mp ht).1.eventually (gt_mem_nhds zero_lt_one)] with i hi ha ht₁
  have hm := layer_mass B hB (p i) ht₁.le hc hc' ha.le (le_refl r)
  have hp := (p i).time
  simp only [Pi.div_apply]
  rw [le_div_iff₀ (hnorm i),mul_assoc]
  refine (mul_le_mul_of_nonneg_left hm (exp_pos _).le).trans ?_
  rw [← mul_assoc,mul_comm (exp _),mul_assoc,mul_left_comm (exp _),← exp_add]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_)
    (by positivity)) (amp_pos _).le
  rw [div_eq_mul_inv,div_eq_mul_inv,← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end Trial
end Lift
end Vision
end BridgeSpectrum

