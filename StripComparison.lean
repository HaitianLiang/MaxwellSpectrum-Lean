import ParallelLines

/-! Quantitative conversion of two weighted trace comparisons and total conductance into the sharp lower estimate. -/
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

/-- The two intervals are ordered in a real lift of one period. The weights may
select only a part of each conducting strip. -/
structure Strips where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  first : a < b
  apart : b ≤ c
  second : c < d
  period : d ≤ a + π
  w : Point → ℝ
  v : Point → ℝ
  positive : ∀ q, 0 ≤ w q ∧ 0 ≤ v q
  small : ∀ q, w q ≤ (resistance p q a b)⁻¹ ∧ v q ≤ (resistance p q c d)⁻¹
  mass : Integrable (fun q => w q + v q)

variable {p} (S : Strips p)

def Strips.conductance := ∫ q, S.w q + S.v q

def Strips.error (f : smooth) (m : ℝ) (q : Point) :=
  S.w q * (f.val (pose q S.b)-f.val (pose q S.a)-m)^2 +
  S.v q * (f.val (pose q S.d)-f.val (pose q S.c)+m)^2

theorem difference_sq {δ : ℝ} (_hδ : 0 < δ) (x m : ℝ) :
    δ*m^2 ≤ δ*(1+δ)*x^2+(1+δ)*(x-m)^2 := by
  linarith only [sq_nonneg ((1+δ)*x-m)]

theorem Strips.compare (f : smooth) (m : ℝ) {δ : ℝ} (hδ : 0 < δ) (q : Point) :
    δ*m^2*(S.w q+S.v q) ≤ δ*(1+δ)*lineSum p f S.a S.b S.c S.d q + (1+δ)*S.error f m q := by
  let x := f.val (pose q S.b)-f.val (pose q S.a)
  let y := f.val (pose q S.d)-f.val (pose q S.c)
  have h₁ := mul_le_mul_of_nonneg_right (difference_sq hδ x m) (S.positive q).1
  have h₂ := mul_le_mul_of_nonneg_right (difference_sq hδ y (-m)) (S.positive q).2
  have h₃ := mul_le_mul_of_nonneg_left (S.small q).1
    (show 0 ≤ δ*(1+δ)*x^2 by positivity)
  have h₄ := mul_le_mul_of_nonneg_left (S.small q).2
    (show 0 ≤ δ*(1+δ)*y^2 by positivity)
  change δ*m^2*(S.w q+S.v q) ≤ δ*(1+δ)*
    (x^2/resistance p q S.a S.b + y^2/resistance p q S.c S.d) +
    (1+δ)*(S.w q*(x-m)^2+S.v q*(y+m)^2)
  simp only [div_eq_mul_inv]
  linear_combination h₁ + h₂ + h₃ + h₄

theorem Strips.matching (hvol : K.vol = (volume : Measure Pose).restrict fundamental)
    (hK : SmoothKernel K) {δ : ℝ} (hδ : 0 < δ) (hu : δ ≤ 1/2)
    (hC : (1-δ)*p.data.gate ≤ S.conductance) (f : smooth) (m : ℝ)
    (hi : Integrable (S.error f m)) (he : (∫ q, S.error f m q) ≤ δ^2*dirichlet p f) :
    p.data.gate*m^2 ≤ (1+7*δ)*dirichlet p f := by
  obtain ⟨hI,hL⟩ := two_strips p f hK hvol S.first S.apart S.second S.period
  have h := integral_mono (S.mass.const_mul (δ*m^2))
    ((hI.const_mul (δ*(1+δ))).add (hi.const_mul (1+δ))) (S.compare f m hδ)
  rw [integral_add' (hI.const_mul _) (hi.const_mul _),integral_const_mul,integral_const_mul,
    integral_const_mul] at h
  have hE : 0 ≤ dirichlet p f := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have hmain : (1-δ)*(p.data.gate*m^2) ≤ (1+δ)^2*dirichlet p f := by
    apply le_of_mul_le_mul_left _ hδ
    unfold Strips.conductance at hC
    linarith only [h,mul_le_mul_of_nonneg_left hC (show 0 ≤ δ*m^2 by positivity),
      mul_le_mul_of_nonneg_left hL (show 0 ≤ δ*(1+δ) by positivity),
      mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 1+δ)]
  have hnum : (1+δ)^2 ≤ (1-δ)*(1+7*δ) := by
    nlinarith only [mul_nonneg hδ.le (sub_nonneg.mpr hu)]
  apply le_of_mul_le_mul_left _ (show 0 < 1-δ by linarith)
  rw [← mul_assoc (1-δ) (1+7*δ)]
  exact hmain.trans (mul_le_mul_of_nonneg_right hnum hE)

end Trial
end Lift
end Vision
end BridgeSpectrum
