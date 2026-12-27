import SpeedLimit

/-! Gaussian law of each projected tangent increment, centred first moment and covariance. -/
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

open ProbabilityTheory
open scoped NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem gauss_moments {X : Ω → ℝ} {v : ℝ≥0} (hX : μ.map X = gaussianReal 0 v) :
    Integrable X μ ∧ (∫ ω, X ω ∂μ) = 0 ∧
    Integrable (fun ω => X ω^2) μ ∧ (∫ ω, X ω^2 ∂μ) = (v:ℝ) := by
  let F := fun t : ℝ => exp ((v:ℝ)*t^2/2)
  have hm : mgf X μ = F := by funext t; simp [mgf_gaussianReal hX,F]
  have hs : integrableExpSet X μ = univ := by
    apply eq_univ_of_forall
    intro t
    change Integrable (fun ω => exp (t*X ω)) μ
    by_contra h
    have hn : mgf X μ t = 0 := integral_undef h
    rw [hm] at hn
    exact (exp_pos _).ne' hn
  have h0 : (0:ℝ) ∈ interior (integrableExpSet X μ) := by simp [hs]
  have hF (x : ℝ) : HasDerivAt F (F x * ((v:ℝ)*x)) x := by
    unfold F
    convert ((((hasDerivAt_id' x).pow 2).const_mul (v:ℝ)).div_const 2).exp using 1
    norm_num; ring
  have hd : deriv F = fun x => F x * ((v:ℝ)*x) := funext fun x => (hF x).deriv
  have h1 := iteratedDeriv_mgf_zero h0 1
  have h2 := iteratedDeriv_mgf_zero h0 2
  rw [hm,iteratedDeriv_succ,iteratedDeriv_zero,hd] at h1
  rw [hm,iteratedDeriv_succ,iteratedDeriv_succ,iteratedDeriv_zero,hd,
    ((hF 0).mul ((hasDerivAt_id' (0:ℝ)).const_mul (v:ℝ))).deriv] at h2
  exact ⟨by simpa using integrable_pow_of_mem_interior_integrableExpSet h0 1,
    by simpa using h1.symm,integrable_pow_of_mem_interior_integrableExpSet h0 2,
    by simpa [F] using h2.symm⟩

variable (A : Wiener μ)

theorem terminal_law : μ.map (fun ω => A.W ω 1) = stdLaw := by
  obtain ⟨v,hv,he⟩ := A.finite 1 (fun _ => 1) (fun _ => 1)
    (by intro i; constructor <;> norm_num) 0
  simp [linearObs] at he
  simp [brownVar] at hv
  rw [he,hv]
  rfl

theorem terminal_meas : Measurable (fun ω => A.W ω 1) :=
  A.joint.comp (measurable_id.prodMk measurable_const)

variable [IsProbabilityMeasure μ]

theorem tangent_law (z : Pose) (D : Pose →L[ℝ] ℝ) :
    ∃ v : ℝ≥0, (v:ℝ) = D (direction 0 z)^2 + D (direction 1 z)^2 ∧
      (sampleLaw μ).map (fun w => D (speed A 0 z.2.2 w)) = gaussianReal 0 v := by
  let c := D (direction 1 z)
  let d := D (direction 0 z)
  have h₁ := gaussianReal_map_const_mul (μ := 0) (v := 1) c
  have h₂ := gaussianReal_map_const_mul (μ := 0) (v := 1) d
  have hh : pairLaw.map Prod.fst = stdLaw := by simp [pairLaw]
  rw [mul_zero,mul_one,← show μ.map (fun ω => A.W ω 1) = gaussianReal 0 1 from terminal_law A,
    Measure.map_map (by fun_prop) (terminal_meas A)] at h₁
  rw [mul_zero,mul_one,← show pairLaw.map Prod.fst = gaussianReal 0 1 from hh,
    Measure.map_map (by fun_prop) measurable_fst] at h₂
  have he := sum_normal (m := μ) (n := pairLaw) (f := fun ω => c*A.W ω 1)
    (g := fun w => d*w.1) (measurable_const.mul (terminal_meas A)) (by fun_prop) h₁ h₂
  refine ⟨_,?_,Eq.trans ?_ he⟩
  · exact add_comm (c^2) (d^2)
  · congr 1
    funext w
    rw [speed_zero,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    unfold c d; ring

theorem tangent_moments (z : Pose) (D : Pose →L[ℝ] ℝ) :
    let f := fun w => D (speed A 0 z.2.2 w)
    Integrable f (sampleLaw μ) ∧ (∫ w, f w ∂sampleLaw μ) = 0 ∧
    Integrable (fun w => f w^2) (sampleLaw μ) ∧
    (∫ w, f w^2 ∂sampleLaw μ) = D (direction 0 z)^2 + D (direction 1 z)^2 := by
  obtain ⟨v,hv,h⟩ := tangent_law A z D
  rw [← hv]
  exact gauss_moments h

theorem envelope_moment (n : ℕ) : Integrable (fun w => envelope A w ^ n) (sampleLaw μ) := by
  have h₁ : (sampleLaw μ).map (fun w => w.2.1) = stdLaw := by
    rw [show (fun w : Ω × Point => w.2.1) = Prod.fst ∘ Prod.snd from rfl,
      ← Measure.map_map measurable_fst measurable_snd]; simp [sampleLaw,pairLaw]
  have h₂ : (sampleLaw μ).map (fun w => w.2.2) = stdLaw := by
    rw [show (fun w : Ω × Point => w.2.2) = Prod.snd ∘ Prod.snd from rfl,
      ← Measure.map_map measurable_snd measurable_snd]; simp [sampleLaw,pairLaw]
  have h₃ : (sampleLaw μ).map (fun w => A.W w.1 1) = stdLaw := by
    rw [show (fun w : Ω × Point => A.W w.1 1) = (fun ω => A.W ω 1) ∘ Prod.fst from rfl,
      ← Measure.map_map (terminal_meas A) measurable_fst]; simp [sampleLaw,terminal_law]
  have aux {X : Ω × Point → ℝ} (hX : (sampleLaw μ).map X = stdLaw) :
      Integrable (fun w => |X w|^n) (sampleLaw μ) := by
    have hs : integrableExpSet X (sampleLaw μ) = univ := by
      apply eq_univ_of_forall
      intro t
      change Integrable (fun ω => exp (t*X ω)) (sampleLaw μ)
      by_contra h
      have hn : mgf X (sampleLaw μ) t = 0 := integral_undef h
      unfold stdLaw at hX
      rw [mgf_gaussianReal hX] at hn
      exact (exp_pos _).ne' hn
    have h0 : (0:ℝ) ∈ interior (integrableExpSet X (sampleLaw μ)) := by simp [hs]
    simpa [abs_pow] using (integrable_pow_of_mem_interior_integrableExpSet h0 n).abs
  have he (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : max x y ^ n = max (x^n) (y^n) := by
    rcases le_total x y with h|h
    · rw [max_eq_right h,max_eq_right (pow_le_pow_left₀ hx h _)]
    · rw [max_eq_left h,max_eq_left (pow_le_pow_left₀ hy h _)]
  have e (w : Ω × Point) : envelope A w ^ n = max (1^n)
      (max (4^n * max (|w.2.1|^n) (|w.2.2|^n)) (|A.W w.1 1|^n)) := by
    unfold envelope
    rw [he _ _ (by positivity) (by positivity),he _ _ (by positivity) (by positivity),
      mul_pow,he _ _ (by positivity) (by positivity)]
  simp_rw [e]
  exact (integrable_const _).sup ((((aux h₁).sup (aux h₂)).const_mul _).sup (aux h₃))

end Regularity
end Sew
end Lift
end Vision
end BridgeSpectrum
