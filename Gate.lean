import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The exact one-dimensional resistance in Section 2 of MaxwellSpectrum.tex. -/
open MeasureTheory Real Set
noncomputable section
namespace SharpGate

def beta (p x : ℝ) : ℝ := x ^ (p - 1) * (1 - x) ^ ((1 - p) - 1)

theorem real_beta {p : ℝ} (hp : 0 < p) (hq : p < 1) :
    ∫ x in Ioo (0 : ℝ) 1, beta p x = π / Real.sin (π * p) := by
  have hb := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := (p : ℂ)) (t := 1-p)
    (by simpa) (by simp; linarith)
  rw [Complex.Gamma_mul_Gamma_one_sub, add_sub_cancel, Complex.Gamma_one, one_mul,
      Complex.betaIntegral, intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
      integral_Ioc_eq_integral_Ioo] at hb
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, Complex.ofReal_div, Complex.ofReal_sin, Complex.ofReal_mul,
      hb]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  have h₁ := hx.1.le
  have h₂ : 0 ≤ 1 - x := by linarith [hx.2]
  simp only [beta, Complex.ofReal_mul, Complex.ofReal_cpow h₁,
    Complex.ofReal_cpow h₂, Complex.ofReal_sub, Complex.ofReal_one]


variable {A B a b : ℝ}

def lift (A B s x : ℝ) : ℝ :=
  B * exp (s*x) / (A + B * exp (s*x))

private theorem lift01 (hA : 0 < A) (hB : 0 < B) (s x : ℝ) :
    lift A B s x ∈ Ioo (0 : ℝ) 1 := by
  unfold lift
  constructor
  · positivity
  · exact (div_lt_one (by positivity)).mpr (by linarith)

private theorem complement (hA : 0 < A) (hB : 0 < B) (s x : ℝ) :
    1 - lift A B s x = A / (A + B * exp (s*x)) := by
  have hd : 0 < A + B * exp (s*x) := by positivity
  unfold lift
  field_simp

private theorem liftDeriv (hA : 0 < A) (hB : 0 < B) (s x : ℝ) :
    HasDerivAt (lift A B s) (s * lift A B s x * (1 - lift A B s x)) x := by
  have h := (((hasDerivAt_id' x).const_mul s).exp).const_mul B
  have hd : 0 < A + B * exp (s*x) := by positivity
  rw [complement hA hB]
  convert h.div (h.const_add A) hd.ne' using 1
  unfold lift
  field_simp
  ring

private theorem liftImage (hA : 0 < A) (hB : 0 < B) {s : ℝ} (hs : 0 < s) :
    lift A B s '' univ = Ioo (0 : ℝ) 1 := by
  apply Set.Subset.antisymm
  · rintro z ⟨x,_,rfl⟩
    exact lift01 hA hB s x
  intro z hz
  have h₁ : 0 < z := hz.1
  have h₂ : 0 < 1 - z := sub_pos.mpr hz.2
  let u := A * z / (B * (1 - z))
  have hu : 0 < u := by unfold u; positivity
  refine ⟨log u / s, mem_univ _, ?_⟩
  unfold lift
  rw [mul_div_cancel₀ _ hs.ne', exp_log hu]
  apply (div_eq_iff (by positivity : A + B * u ≠ 0)).mpr
  unfold u
  field_simp
  ring

def weight (A B a b x : ℝ) : ℝ :=
  A * exp (-(a*x)) + B * exp (b*x)

theorem weight_pos (hA : 0 < A) (hB : 0 < B) (a b x : ℝ) :
    0 < weight A B a b x := by unfold weight; positivity

private theorem weight_form (A B a b x : ℝ) :
    weight A B a b x = (A + B * exp ((a+b)*x)) / exp (a*x) := by
  unfold weight
  rw [add_mul, exp_add, exp_neg]
  field_simp
  ring

private theorem pointwise (hA : 0 < A) (hB : 0 < B) (ha : 0 < a) (hb : 0 < b)
    (x : ℝ) :
    let s := a+b
    let p := a/s
    let u := lift A B s x
    |s*u*(1-u)| • beta p u =
      (s * A ^ (1-p) * B ^ p) * (weight A B a b x)⁻¹ := by
  let s := a+b
  let p := a/s
  let u := lift A B s x
  change |s * u * (1-u)| • beta p u =
    s * A ^ (1-p) * B ^ p * (weight A B a b x)⁻¹
  have hs : 0 < s := add_pos ha hb
  have hu : 0 < u := (lift01 hA hB s x).1
  have hv : 0 < 1 - u := sub_pos.mpr (lift01 hA hB s x).2
  have he : |s*u*(1-u)| • beta p u = s * u^p * (1-u)^(1-p) := by
    rw [abs_of_pos (by positivity), smul_eq_mul, beta, Real.rpow_sub_one hu.ne',
      Real.rpow_sub_one hv.ne']
    field_simp
    ring
  rw [he]
  have hd : 0 < A + B * exp (s*x) := by positivity
  have he₁ : (exp (s*x))^p = exp (a*x) := by
    rw [← Real.exp_mul]
    congr 1
    unfold p
    field_simp
    ring
  have he₂ : ((A+B*exp (s*x))^p) * ((A+B*exp (s*x))^(1-p)) = A+B*exp (s*x) := by
    rw [← Real.rpow_add hd, add_sub_cancel, Real.rpow_one]
  have hv' : 1-u = A / (A+B*exp (s*x)) := complement hA hB s x
  rw [hv']
  unfold u lift
  rw [Real.div_rpow (by positivity) hd.le, Real.div_rpow hA.le hd.le,
    Real.mul_rpow hB.le (exp_pos _).le, he₁, weight_form]
  change s * (B^p * exp (a*x) / (A+B*exp (s*x))^p) *
    (A^(1-p) / (A+B*exp (s*x))^(1-p)) =
    s*A^(1-p)*B^p*((A+B*exp (s*x))/exp (a*x))⁻¹
  rw [mul_assoc s, div_mul_div_comm, he₂]
  rw [inv_div]
  ring


/-- The coefficient of equation (2.11). -/
def conductance (A B a b : ℝ) : ℝ :=
  (a+b)/π * sin (π * (b/(a+b))) * A ^ (b/(a+b)) * B ^ (a/(a+b))

/-- Logistic substitution with no asymptotic or integration hypotheses. -/
theorem resistance (hA : 0 < A) (hB : 0 < B) (ha : 0 < a) (hb : 0 < b) :
    conductance A B a b * (∫ x : ℝ, (weight A B a b x)⁻¹) = 1 := by
  let s := a+b
  let p := a/s
  have hs : 0 < s := add_pos ha hb
  have hp : 0 < p := div_pos ha hs
  have hq : p < 1 := (div_lt_one hs).mpr (by unfold s; linarith)
  have hsin : 0 < Real.sin (π*p) := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hp)
    (by simpa only [mul_one] using mul_lt_mul_of_pos_left hq pi_pos)
  have hinj : InjOn (lift A B s) univ := by
    apply Function.Injective.injOn
    apply StrictMono.injective
    apply strictMono_of_deriv_pos
    intro x
    rw [(liftDeriv hA hB s x).deriv]
    exact mul_pos (mul_pos hs (lift01 hA hB s x).1)
      (sub_pos.mpr (lift01 hA hB s x).2)
  have eq := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun x _ => (liftDeriv hA hB s x).hasDerivWithinAt) hinj (beta p)
  rw [liftImage hA hB hs, real_beta hp hq, setIntegral_univ] at eq
  have eq' : π / sin (π*p) =
      (s * A ^ (1-p) * B ^ p) * (∫ x : ℝ, (weight A B a b x)⁻¹) := by
    rw [eq, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall (fun x => pointwise hA hB ha hb x))
  have hq' : b/(a+b) = 1-p := by
    unfold p s
    have hab : 0 < a+b := hs
    field_simp
  have hsin' : sin (π * (1-p)) = sin (π * p) := by
    rw [mul_sub, mul_one, Real.sin_pi_sub]
  unfold conductance
  rw [hq', hsin']
  change s/π*sin (π*p)*A^(1-p)*B^p*(∫ x : ℝ, (weight A B a b x)⁻¹) = 1
  calc
    _ = sin (π*p)/π * ((s * A ^ (1-p) * B ^ p) *
        (∫ x : ℝ, (weight A B a b x)⁻¹)) := by ring
    _ = 1 := by rw [← eq']; field_simp [Real.pi_ne_zero]

def admissible (w u : ℝ → ℝ) : Prop :=
  Integrable u ∧ (∫ x, u x) = 1 ∧ Integrable (fun x => w x * (u x)^2)

def costs (w : ℝ → ℝ) : Set ℝ :=
  {c | ∃ u : ℝ → ℝ, admissible w u ∧ (∫ x, w x * (u x)^2) = c}

/-- Square completion for any positive measurable resistance with a normalized reciprocal. -/
theorem least_of_normalized {w : ℝ → ℝ} (hw : ∀ x, 0 < w x) {C : ℝ}
    (hn : C * (∫ x, (w x)⁻¹) = 1) : IsLeast (costs w) C := by
  have hi : Integrable (fun x => (w x)⁻¹) := by
    by_contra h
    rw [integral_undef h, mul_zero] at hn
    exact zero_ne_one hn
  have he : (∫ x, C^2 * (w x)⁻¹) = C := by
    rw [integral_const_mul, pow_two, mul_assoc, hn, mul_one]
  have hE := hi.const_mul (C^2)
  constructor
  · let u := fun x => C * (w x)⁻¹
    have hident : (fun x => w x * (u x)^2) = (fun x => C^2 * (w x)⁻¹) := by
      funext x
      dsimp [u]
      field_simp [(hw x).ne']
      ring
    refine ⟨u, ⟨hi.const_mul C, ?_, ?_⟩, ?_⟩
    · exact (integral_const_mul C (fun x => (w x)⁻¹)).trans hn
    · rw [hident]; exact hE
    · rw [hident]; exact he
  · rintro v ⟨u,⟨hu,hm,hq⟩,rfl⟩
    have hl : (fun x => (2*C) * u x - C^2 * (w x)⁻¹) ≤
        (fun x => w x * (u x)^2) := by
      intro x
      dsimp
      rw [← div_eq_mul_inv]
      apply (sub_le_comm.mp ?_)
      rw [le_div_iff₀ (hw x)]
      nlinarith only [sq_nonneg (C - w x * u x)]
    have hb' := integral_mono ((hu.const_mul (2*C)).sub hE) hq hl
    simp only [Pi.sub_apply] at hb'
    rw [integral_sub (hu.const_mul (2*C)) hE, integral_const_mul, hm, he] at hb'
    linarith

/-- The exact infimum and attainment over all admissible slopes of unit integral. -/
theorem gate_minimum (hA : 0 < A) (hB : 0 < B) (ha : 0 < a) (hb : 0 < b) :
    IsLeast (costs (weight A B a b)) (conductance A B a b) :=
  least_of_normalized (weight_pos hA hB a b) (resistance hA hB ha hb)

end SharpGate

