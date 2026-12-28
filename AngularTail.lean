import AngularBumps

/-! The Gaussian exponential moment controls the cost of every linear
combination of the smooth, separated trial functions. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal RealInnerProductSpace
namespace MaxwellNetwork.Roots
open BridgeSpectrum
variable {n : ℕ}
namespace Angular
variable {d : ℕ}
open scoped Manifold ContDiff
variable {Q : Type*} [MetricSpace Q] [ChartedSpace (Coord d) Q] {ℓ T : ℝ}
namespace Cover
variable (A : Cover Q d n ℓ)

theorem normal_moment {k : ℝ} (hk : k < 1/2) :
    Integrable (fun x : Coord d => exp (k*lengthSq x)) (vectorLaw d) := by
  have h : Measurable (fun x : Coord d => exp (k*lengthSq x)) := by unfold lengthSq; fun_prop
  refine ⟨h.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => (exp_pos _).le),vector_density,
    lintegral_withDensity_eq_lintegral_mul _ stdWeight_meas h.ennreal_ofReal]
  let t := 1/(1-2*k)
  have ht : 0 < t := one_div_pos.mpr (by linarith)
  have he (x : Coord d) : stdWeight x * ENNReal.ofReal (exp (k*lengthSq x)) =
      gaussianFactor d * radial t x := by
    rw [stdWeight_formula,mul_assoc,radial,radial,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
    congr 3
    unfold t
    have hh : 1-2*k ≠ 0 := by linarith
    field_simp
    ring
  change (∫⁻ x : Coord d, stdWeight x * ENNReal.ofReal (exp (k*lengthSq x))) < ⊤
  simp_rw [he]
  rw [lintegral_const_mul _ (radial_meas _),radial_volume ht]
  exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
    (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)

theorem radius {u : ℝ} (hl : 0 < ℓ) (hu : 0 < u) (h : u < ℓ^2/2) :
    ∃ r k : ℝ, 0 < r ∧ r < ℓ/2 ∧ 0 < k ∧ k < 1/2 ∧ u = 4*k*r^2 := by
  have h0 : 0 < Real.sqrt (u/2) := by positivity
  obtain ⟨r,hr,hr'⟩ := exists_between
    (Real.sqrt_lt' (by positivity : 0 < ℓ/2) |>.mpr (show u/2 < (ℓ/2)^2 by linarith))
  have hp := h0.trans hr
  have ha := Real.sq_sqrt (by positivity : 0 ≤ u/2)
  refine ⟨r,u/(4*r^2),hp,hr',by positivity,(div_lt_iff₀ (by positivity)).mpr ?_,?_⟩
  · nlinarith
  field_simp
  ring

theorem sample_tail {r k u : ℝ} (ht : 0 < T) (hr : 0 < r) (hk : 0 < k) (he : u = 4*k*r^2)
    (i) (x : Coord d) (hx : ¬ dist (A.proj (A.sample T i x)) (A.proj (A.h i)) < r) :
    1 ≤ exp (-u/T) * exp (k*lengthSq x) := by
  have h := (pow_le_pow_left₀ hr.le (le_of_not_gt hx) 2).trans (A.metric _ _)
  have h' : lengthSq (A.sample T i x-A.h i) = (T/4)*lengthSq x := by
    rw [sample,add_sub_cancel_right,lengthSq,lengthSq,mul_sum]
    simp only [Pi.smul_apply,smul_eq_mul,mul_pow,Real.sq_sqrt (by positivity : 0 ≤ T/4)]
  rw [h'] at h
  rw [← exp_add,Real.one_le_exp_iff]
  have hb : u/T ≤ k*lengthSq x :=
    (div_le_iff₀ ht).mpr (by nlinarith [mul_le_mul_of_nonneg_left h hk.le])
  rw [neg_div]; linarith

variable [CompactSpace Q] [IsManifold 𝓘(ℝ,Coord d) ∞ Q]
theorem trial {u : ℝ} (hl : 0 < ℓ) (hu : 0 < u) (h : u < ℓ^2/2) :
    ∃ (C : ℝ) (U : Coeff n →ₗ[ℝ] A.tests), 0 < C ∧
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ a : Coeff n, lengthSq a ≤ 2*A.mass t (U a) ∧
      A.cost t (U a) ≤ C*exp (-u/t)*lengthSq a := by
  obtain ⟨r,k,hr,hr',hk,hk',he⟩ := radius hl hu h
  obtain ⟨B,U,hB,hb,hU⟩ := A.cutoffs hr'
  let W := fun x : Coord d => exp (k*lengthSq x)
  let M := ∫ x, W x ∂vectorLaw d
  have hi : Integrable W (vectorLaw d) := normal_moment hk'
  have hM : 0 ≤ M := integral_nonneg fun _ => (exp_pos _).le
  refine ⟨n*B*M+1,U,by positivity,?_⟩
  have hd : Tendsto (fun t : ℝ => exp (-u/t)*M) (𝓝[>] 0) (𝓝 0) := by
    have hz : Tendsto (fun t : ℝ => -u/t) (𝓝[>] 0) atBot := by
      simp_rw [div_eq_mul_inv]
      exact tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg (neg_neg_of_pos hu)
    have hl' := (Real.tendsto_exp_atBot.comp hz).mul_const M
    simpa [Function.comp_def] using hl'
  filter_upwards [self_mem_nhdsWithin,hd.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))]
    with t ht ht'
  change 0 < t at ht
  change exp (-u/t)*M < 1/2 at ht'
  intro a
  let f := U a
  have ha : 0 ≤ lengthSq a := sum_nonneg fun _ _ => sq_nonneg _
  constructor
  · unfold lengthSq mass
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    have H : (a i)^2 ≤ A.square t f i + (a i)^2*exp (-u/t)*M := by
      let c := (a i)^2*exp (-u/t)
      have hI : Integrable (fun x => f.val (A.sample t i x)^2) (vectorLaw d) :=
        (A.mem f i).integrable_sq
      have hn := integral_mono (integrable_const ((a i)^2)) (hI.add (hi.const_mul c)) (by
        intro x
        change (a i)^2 ≤ f.val (A.sample t i x)^2 + c*W x
        by_cases hz : dist (A.proj (A.sample t i x)) (A.proj (A.h i)) < r
        · rw [show f.val (A.sample t i x) = a i from (hU _ _ _ hz).1]
          exact le_add_of_nonneg_right (by unfold W c; positivity)
        have hw : 1 ≤ exp (-u/t)*W x := A.sample_tail ht hr hk he i x hz
        unfold c
        nlinarith only [sq_nonneg (f.val (A.sample t i x)),mul_le_mul_of_nonneg_left hw (sq_nonneg (a i))])
      simp only [Pi.add_apply] at hn
      rw [integral_const,show (vectorLaw d).real Set.univ = 1 by simp,one_smul,
        integral_add hI (hi.const_mul _),integral_const_mul] at hn
      exact hn
    change (a i)^2 ≤ 2*A.square t f i
    nlinarith [mul_le_mul_of_nonneg_left ht'.le (sq_nonneg (a i))]
  have hg (i) : A.grad t f i ≤ (lengthSq a*B*exp (-u/t))*M := by
    let c := lengthSq a*B*exp (-u/t)
    have hn := integral_mono (A.grad_mem (T:=t) f i) (hi.const_mul c) (by
      intro x
      change A.fee f (A.sample t i x) ≤ c*W x
      by_cases hz : dist (A.proj (A.sample t i x)) (A.proj (A.h i)) < r
      · rw [show A.fee f (A.sample t i x) = 0 from (hU _ _ _ hz).2]
        unfold c W; positivity
      have hw : 1 ≤ exp (-u/t)*W x := A.sample_tail ht hr hk he i x hz
      exact (hb a _).trans (by unfold c; rw [mul_assoc]; exact le_mul_of_one_le_right (by positivity) hw))
    rw [integral_const_mul] at hn
    exact hn
  apply (sum_le_sum (s := univ) fun i _ => hg i).trans
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  nlinarith only [mul_nonneg (exp_pos (-u/t)).le ha]

end Cover
end Angular
end MaxwellNetwork.Roots
