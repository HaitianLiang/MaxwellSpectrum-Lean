import SampleTransport

/-! Uniform integrable estimates for differentiation under the sampled transition. -/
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

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (A : Wiener μ)
    {k : Pose → ℝ} {L t b : ℝ}

theorem speed_all (ht : 0 < t) :
    ∀ᵐ w ∂sampleLaw μ, ∀ a, ‖speed A t a w‖ ≤ envelope A w := by
  have hh : ∀ᵐ w ∂sampleLaw μ, good (gram A t w.1) :=
    Measure.quasiMeasurePreserving_fst.ae (gram_good A ht)
  filter_upwards [hh] with w hw a
  have h := spin_bound hw (unit_trace (φ := fun u => √t*A.W w.1 u)
    (continuous_const.mul (A.cont w.1))) a w.2
  simp only [speed,pose,hor,Prod.norm_def,norm_eq_abs] at *
  rw [← max_assoc]
  exact le_trans (max_le_max h le_rfl) (le_max_right _ _)

def mass (b : ℝ) (w : Ω × Point) := (1+√b)*envelope A w

theorem mass_one (b : ℝ) (w : Ω × Point) : 1 ≤ mass A b w :=
  one_le_mul_of_one_le_of_one_le (by linarith [sqrt_nonneg b]) (env_one A w)

theorem mass_int [IsProbabilityMeasure μ] (b : ℝ) (n : ℕ) :
    Integrable (fun w => mass A b w ^ n) (sampleLaw μ) := by
  simp only [mass,mul_pow]
  exact (envelope_moment A n).const_mul _

theorem push_bound (ht : 0 < t) (hb : t ≤ b) :
    ∀ᵐ w ∂sampleLaw μ, ∀ z v, ‖push A t z v w‖ ≤ mass A b w * ‖v‖ ∧
      ∀ u, ‖bend A t z u v w‖ ≤ mass A b w * ‖v‖ * ‖u‖ := by
  filter_upwards [speed_all A ht] with w hw z v
  have ha : 0 < envelope A w := lt_of_lt_of_le zero_lt_one (env_one _ _)
  have he := (J_le _).trans (hw z.2.2)
  have hg := sqrt_le_sqrt hb
  have h := mul_le_mul (mul_le_mul hg (angle_le v) (abs_nonneg _) (sqrt_nonneg _)) he
    (norm_nonneg _) (by positivity)
  constructor
  · refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    unfold mass
    nlinarith only [h,mul_le_mul_of_nonneg_right (env_one A w) (norm_nonneg v)]
  intro u
  unfold bend
  rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (sqrt_nonneg _),
    mul_right_comm _ |u.2.2|]
  have h' := (mul_le_mul_of_nonneg_left (J_le _) (show 0 ≤ √t*|v.2.2| by positivity)).trans h
  apply mul_le_mul (h'.trans ?_) (angle_le u) (abs_nonneg _) _
  · unfold mass; nlinarith [mul_nonneg ha.le (norm_nonneg v)]
  · exact mul_nonneg (zero_le_one.trans (mass_one _ _ _)) (norm_nonneg _)

theorem pull_bounds (hk : Control k L) (ht : 0 < t) (hb : t ≤ b) (u v : Pose) :
    ∀ᵐ w ∂sampleLaw μ, ∀ z, ‖pull A k t z v w‖ ≤ L*‖v‖*mass A b w ∧
      ‖pullTwo A k t z u v w‖ ≤ 2*L*‖u‖*‖v‖*mass A b w^2 := by
  filter_upwards [push_bound A ht hb] with w hw z
  have h := hk.jet (draw A t z w)
  have hL := h.nonneg
  have m := mass_one A b w
  constructor
  · exact ((ContinuousLinearMap.le_of_opNorm_le _ h.fst _).trans
      (mul_le_mul_of_nonneg_left (hw z v).1 hL)).trans_eq (by ring)
  refine (norm_add_le _ _).trans ?_
  have hm := zero_le_one.trans m
  have hc := (ContinuousLinearMap.le_of_opNorm_le _
    (ContinuousLinearMap.le_of_opNorm_le _ h.snd (push A t z u w)) (push A t z v w)).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (hw z u).1 hL) (hw z v).1 (norm_nonneg _) (by positivity))
  have hd := (ContinuousLinearMap.le_of_opNorm_le _ h.fst _).trans
      (mul_le_mul_of_nonneg_left ((hw z v).2 u) hL)
  refine (add_le_add hc hd).trans ?_
  nlinarith only [mul_le_mul_of_nonneg_left (show mass A b w ≤ mass A b w^2 by nlinarith)
    (show 0 ≤ L*‖u‖*‖v‖ by positivity)]

theorem pull_meas (hk : ContDiff ℝ 2 k) (t : ℝ) (z u v : Pose) :
    Measurable (pull A k t z v) ∧ Measurable (pullTwo A k t z u v) := by
  let p := fun (a : Pose × Pose) => v + (√t*v.2.2) • J a.2
  let q := fun (a : Pose × Pose) => u + (√t*u.2.2) • J a.2
  let r := fun (a : Pose × Pose) => (√t*v.2.2*u.2.2) • J (J a.2)
  have hp : Continuous p := by unfold p J; fun_prop
  have hq : Continuous q := by unfold q J; fun_prop
  have hr : Continuous r := by unfold r J; fun_prop
  have hm := (draw_meas A t z).prodMk (speed_meas A t z.2.2)
  have d : Continuous (fun a : Pose × Pose => fderiv ℝ k a.1) := (d₂ hk).continuous.comp continuous_fst
  have e : Continuous (fun a : Pose × Pose => fderiv ℝ (fderiv ℝ k) a.1) :=
    ((hk.fderiv_right (m := 1) (by norm_num)).continuous_fderiv le_rfl).comp continuous_fst
  have h₁ := (d.clm_apply hp).measurable.comp hm
  have h₂ := (((e.clm_apply hq).clm_apply hp).add (d.clm_apply hr)).measurable.comp hm
  simp only [Function.comp_def,p,q,r] at h₁ h₂
  exact ⟨h₁,h₂⟩

end Regularity
end Sew
end Lift
end Vision
end BridgeSpectrum
