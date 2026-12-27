import TruncatedTime

/-! Continuity of the single-leg density in positive time, retaining all winding numbers. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
open Pair.Rotating
namespace Sew
open scoped ENNReal
namespace Regularity
open Metric

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (B : PinnedGaussian μ)
    {s b t : ℝ}

theorem matrix_time (a l : ℝ) (ω : Ω) (f : ℝ → ℝ) (hf : Continuous f) (hb : ∀ x, |f x| ≤ 1) :
    Continuous (fun t => ∫ u in unitTime, f (angle t a l (B.path ω) u)) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall fun r => (hf.comp (leg_continuous B r a l ω)).aestronglyMeasurable)
    (Eventually.of_forall fun _ => Eventually.of_forall fun x => ?_)
    continuous_const.integrableOn_Icc (Eventually.of_forall fun u => ?_)
  · rw [Real.norm_eq_abs]; exact hb _
  · exact (hf.comp (show Continuous (fun r => angle r a l (B.path ω) u) by
      unfold angle; fun_prop)).tendsto t

theorem terms_time (ht : 0 < t) (a : ℝ) (z : Pose) :
    ∀ᵐ p ∂((Measure.count : Measure ℤ).prod μ), ContinuousAt (fun r => terms B r a p z) t := by
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (all_good B ht a)] with p hp
  let l := inc a p.1 z
  let M := fun r => cov r a (B.path p.2) p.1 z
  have ha : Continuous (fun r => (M r).a) := matrix_time B a l p.2 (fun x => cos x^2)
    (by fun_prop) (by intro x; rw [abs_pow]; exact pow_le_one₀ (by positivity) (abs_cos_le_one _))
  have hb : Continuous (fun r => (M r).b) := matrix_time B a l p.2 (fun x => sin x*cos x)
    (by fun_prop) (by intro x; rw [abs_mul]; exact mul_le_one₀ (abs_sin_le_one _) (by positivity) (abs_cos_le_one _))
  have hd : Continuous (fun r => (M r).d) := matrix_time B a l p.2 (fun x => sin x^2)
    (by fun_prop) (by intro x; rw [abs_pow]; exact pow_le_one₀ (by positivity) (abs_sin_le_one _))
  have he : Continuous (fun r => (M r).det) := (ha.mul hd).sub (hb.pow 2)
  have hm : 0 < (M t).det := (hp l).2.2
  change ContinuousAt (fun r => (√(π*(2*r)))⁻¹ * (1/(π*(2*r)*√(M r).det)) *
    exp (-quadratic (dual (M r)) z.1 z.2.1/(2*r)) * exp (-(inc a p.1 z)^2/(2*r))) t
  simp only [quadratic,dual]
  fun_prop (disch := positivity)

theorem term_upper (hs : 0 < s) (ht : s ≤ t) (hb : t ≤ b) (a : ℝ) (z : Pose)
    (p : ℤ × Ω) (hv : Valid t a (B.path p.2)) :
    terms B t a p z ≤ (baseFactor s * angleCost b a z) *
      √(cov t a (B.path p.2) p.1 z).det⁻¹ * tail 0 p.1 := by
  let D := (cov t a (B.path p.2) p.1 z).det
  have ht' := hs.trans_le ht
  have h₁ : gauss t a p.1 z ≤ angleCost b a z * tail 0 p.1 := by
    rw [tail,pow_zero,one_mul]
    refine le_trans ?_ (gauss_near (ht'.trans_le hb) (mem_ball_self one_pos) a p.1)
    rw [gauss,gauss,exp_le_exp,neg_div,neg_div]
    gcongr
  have hq : 0 ≤ quadratic (dual (cov t a (B.path p.2) p.1 z)) z.1 z.2.1 :=
    le_trans (by positivity) (dual_lower (hv.2 (inc a p.1 z)) (hv.trace p.1 z) z.1 z.2.1)
  have h₂ : kinetic t a (B.path p.2) p.1 z ≤ angleCost b a z * tail 0 p.1 :=
    (mul_le_of_le_one_left (exp_pos _).le (exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) (by positivity)))).trans h₁
  have he : terms B t a p z = baseFactor t * √D⁻¹ * kinetic t a (B.path p.2) p.1 z := by
    simp only [terms,density,baseFactor,kinetic,D,sqrt_inv,one_div,mul_inv]; ring
  have hh := mul_le_mul (mul_le_mul_of_nonneg_right (base_anti hs ht) (sqrt_nonneg D⁻¹)) h₂
    (kinetic_pos _ _ _ _ _).le (mul_nonneg (base_pos hs).le (sqrt_nonneg _))
  exact he.le.trans (hh.trans (le_of_eq (by unfold D; ring)))

variable [IsProbabilityMeasure μ]

theorem tail_le_major (ht : 0 < t) (hB : BridgeLaw B) (a : ℝ) (z : Pose) (m : ℕ) :
    ∀ᵐ p ∂((Measure.count : Measure ℤ).prod μ), Valid t a (B.path p.2) ∧
      tail 0 p.1 * ((cov t a (B.path p.2) p.1 z).det⁻¹)^m ≤ major B t a z m p := by
  have ha := ae_all_iff.mpr (fun n => (weight_spec B hB ht a (inc a n z) m).2.2)
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ha.and (all_good B ht a))] with p hp
  have hv : Valid t a (B.path p.2) := ⟨B.cont _,hp.2⟩
  have h₁ : tail 0 p.1 ≤ tail m p.1 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by simp) (Nat.zero_le m)) (exp_pos _).le
  refine ⟨hv,mul_le_mul h₁ ?_ (pow_nonneg (zero_le_one.trans (hv.one _ _)) _)
    (tail_nn m p.1)⟩
  exact hp.1 p.1 _ (by simp)

theorem profile_time (hB : BridgeLaw B) (ht : 0 < t) (a : ℝ) (z : Pose) :
    ContinuousAt (fun r => profile B r a z) t := by
  let s := t/2
  let b := t+1
  have hs : 0 < s := half_pos ht
  have hm : Icc s b ∈ 𝓝 t := Icc_mem_nhds (by unfold s; linarith) (lt_add_one _)
  let ν := (Measure.count : Measure ℤ).prod μ
  let f := fun r (p : ℤ × Ω) => terms B r a p z
  have hi (r) (hr : r ∈ Icc s b) : Integrable (f r) ν := by
    have hp := positive_profile B hB (hs.trans_le hr.1) a z
    rw [profile_integral B (hs.trans_le hr.1) a] at hp
    by_contra h; exact hp.ne' (integral_undef h)
  have hn (r) (hr : r ∈ Icc s b) (p) : 0 ≤ f r p := by
    have := hs.trans_le hr.1
    unfold f terms density gauss; positivity
  have he : (fun r => profile B r a z) =ᶠ[𝓝 t] fun r => ∫ p, f r p ∂ν := by
    filter_upwards [hm] with r hr
    rw [profile_integral B (hs.trans_le hr.1) a]
  refine ContinuousAt.congr ?_ he.symm
  refine ContinuousWithinAt.continuousAt (truncate_cont (mem_of_mem_nhds hm) hi hn
    (terms_time B ht a z) (major_nn hs 1) ?_) hm
  intro δ hd
  let C := baseFactor s * angleCost b a z
  have hw : Integrable (fun p : ℤ × Ω => tail 0 p.1) ν := by
    refine (major_int B hB hs a z 0).mono'
      (((show Measurable (tail 0) from .of_discrete).comp measurable_fst).aestronglyMeasurable) ?_
    filter_upwards [tail_le_major B hs hB a z 0] with p hp
    simpa only [Real.norm_of_nonneg (tail_nn 0 p.1),pow_zero,mul_one] using hp.2
  refine ⟨_,hw.const_mul (C^2/δ),fun p => mul_nonneg (by positivity) (tail_nn _ _),?_⟩
  intro r hr
  have hr' := hs.trans_le hr.1
  refine ⟨_,(major_int B hB hr' a z 1).const_mul δ,?_,?_⟩
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left ((major_uniform B hB hr' a z 1).trans
      (major_antitone hs hr.1 1)) hd.le
  filter_upwards [tail_le_major B hr' hB a z 1] with p hp
  let D := (cov r a (B.path p.2) p.1 z).det⁻¹
  have hD : 0 ≤ D := zero_le_one.trans (hp.1.one _ _)
  have hu : tail 0 p.1 * D ≤ major B r a z 1 p := by simpa only [pow_one] using hp.2
  refine ⟨mul_nonneg hd.le ((mul_nonneg (tail_nn _ _) hD).trans hu),?_⟩
  have hh : C * √D ≤ C^2/δ + δ*D := by
    rw [← sub_le_iff_le_add,le_div_iff₀ hd]
    nlinarith only [sq_nonneg (C-δ*√D),sq_sqrt hD,sq_nonneg C,
      mul_nonneg (sq_nonneg δ) hD,congrArg (fun r => δ^2*r) (sq_sqrt hD)]
  refine (term_upper B hs hr.1 hr.2 a z p hp.1).trans ?_
  change C * √D * tail 0 p.1 ≤ C^2/δ * tail 0 p.1 + δ * major B r a z 1 p
  linarith only [mul_le_mul_of_nonneg_right hh (tail_nn 0 p.1),mul_le_mul_of_nonneg_left hu hd.le]

end Regularity
end Sew
end Lift
end Vision
end BridgeSpectrum
