import IntegralJets

/-! Second derivative bounds for products and scalar compositions. -/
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

variable {f g : Pose → ℝ} {x : Pose} {r s : ℝ}
theorem d₁ (hf : ContDiff ℝ 2 f) : Differentiable ℝ f :=
  hf.differentiable (by norm_num)
theorem d₂ (hf : ContDiff ℝ 2 f) : Differentiable ℝ (fderiv ℝ f) :=
  (hf.fderiv_right (m := 1) (by norm_num)).differentiable le_rfl

theorem Jet.const (c : ℝ) (z : Pose) : Jet (fun _ => c) z ‖c‖ := by
  exact ⟨contDiff_const, le_rfl, by simp, by simp [fderiv_const]; exact (norm_zero (E := Pose →L[ℝ] Pose →L[ℝ] ℝ)).le.trans (abs_nonneg _)⟩

theorem Jet.lin (L : Pose →L[ℝ] ℝ) (z : Pose) : Jet L z (‖L‖*(1+‖z‖)) := by
  have e : fderiv ℝ (⇑L) = fun _ => L := funext fun _ => L.fderiv
  refine ⟨L.contDiff, (L.le_opNorm z).trans ?_,?_,?_⟩
  · gcongr; linarith
  · rw [e]; nlinarith [norm_nonneg L,norm_nonneg z]
  · rw [e]; rw [fderiv_const_apply]; exact le_trans (norm_zero (E := Pose →L[ℝ] Pose →L[ℝ] ℝ)).le (by positivity)

theorem Jet.add (hf : Jet f x r) (hg : Jet g x s) : Jet (fun y => f y + g y) x (r+s) := by
  have e : fderiv ℝ (fun y => f y + g y) = fun y => fderiv ℝ f y + fderiv ℝ g y :=
    funext fun y => ((d₁ hf.smooth y).hasFDerivAt.add (d₁ hg.smooth y).hasFDerivAt).fderiv
  refine ⟨hf.smooth.add hg.smooth, (norm_add_le ..).trans (add_le_add hf.val hg.val),?_,?_⟩
  · rw [e]; exact (norm_add_le ..).trans (add_le_add hf.fst hg.fst)
  · rw [e, ((d₂ hf.smooth x).hasFDerivAt.add (d₂ hg.smooth x).hasFDerivAt).fderiv]
    exact (norm_add_le (fderiv ℝ (fderiv ℝ f) x) (fderiv ℝ (fderiv ℝ g) x)).trans (add_le_add hf.snd hg.snd)

theorem Jet.neg (hf : Jet f x r) : Jet (fun y => -f y) x r := by
  have e : fderiv ℝ (fun y => -f y) = fun y => -fderiv ℝ f y :=
    funext fun y => (d₁ hf.smooth y).hasFDerivAt.neg.fderiv
  refine ⟨hf.smooth.neg, by rw [norm_neg]; exact hf.val,?_,?_⟩
  · rw [e, norm_neg]; exact hf.fst
  · rw [e, (d₂ hf.smooth x).hasFDerivAt.neg.fderiv]; exact (norm_neg (fderiv ℝ (fderiv ℝ f) x)).le.trans hf.snd

theorem Jet.sub (hf : Jet f x r) (hg : Jet g x s) : Jet (fun y => f y - g y) x (r+s) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem smul_est {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : Pose → E}
    {L : Pose →L[ℝ] ℝ} {A : Pose →L[ℝ] E} (hf : HasFDerivAt f L x) (hv : HasFDerivAt v A x) :
    ‖fderiv ℝ (fun y => f y • v y) x‖ ≤ ‖f x‖*‖A‖ + ‖L‖*‖v x‖ := by
  rw [(hf.smul hv).fderiv]
  exact (norm_add_le (f x • A) (L.smulRight (v x))).trans (add_le_add (norm_smul (f x) A).le
    (ContinuousLinearMap.norm_smulRight_apply L (v x)).le)

theorem Jet.mul (hf : Jet f x r) (hg : Jet g x s) : Jet (fun y => f y * g y) x (4*r*s) := by
  have e : fderiv ℝ (fun y => f y * g y) =
      fun y => f y • fderiv ℝ g y + g y • fderiv ℝ f y :=
    funext fun y => ((d₁ hf.smooth y).hasFDerivAt.mul (d₁ hg.smooth y).hasFDerivAt).fderiv
  have hr := hf.nonneg
  have hs := hg.nonneg
  have b {u v : ℝ} (hu : u ≤ r) (hv : v ≤ s) (hv' : 0 ≤ v) :
      u*v ≤ r*s := mul_le_mul hu hv hv' hr
  refine ⟨hf.smooth.mul hg.smooth,?_,?_,?_⟩
  · rw [norm_mul]
    exact (b hf.val hg.val (norm_nonneg _)).trans (by nlinarith)
  · rw [e]
    refine (norm_add_le (f x • fderiv ℝ g x) (g x • fderiv ℝ f x)).trans
      ((add_le_add (norm_smul (f x) (fderiv ℝ g x)).le (norm_smul (g x) (fderiv ℝ f x)).le).trans ?_)
    rw [mul_comm ‖g x‖]
    exact (add_le_add (b hf.val hg.fst (norm_nonneg _))
      (b hf.fst hg.val (norm_nonneg _))).trans (by nlinarith)
  · have h₁ := (d₁ hf.smooth x).hasFDerivAt
    have h₂ := (d₁ hg.smooth x).hasFDerivAt
    have h₃ := (d₂ hf.smooth x).hasFDerivAt
    have h₄ := (d₂ hg.smooth x).hasFDerivAt
    rw [e, fderiv_add (h₁.smul h₄).differentiableAt (h₂.smul h₃).differentiableAt]
    refine (norm_add_le (fderiv ℝ (fun y => f y • fderiv ℝ g y) x)
      (fderiv ℝ (fun y => g y • fderiv ℝ f y) x)).trans
      ((add_le_add (smul_est h₁ h₄) (smul_est h₂ h₃)).trans ?_)
    have a := b hf.val hg.snd (norm_nonneg (fderiv ℝ (fderiv ℝ g) x))
    have a' := b hf.fst hg.fst (norm_nonneg _)
    have a'' := b hf.snd hg.val (norm_nonneg _)
    nlinarith


theorem compose {g d : ℝ → ℝ} {u M : ℝ} (hf : ContDiff ℝ 2 f)
    (h₁ : ‖fderiv ℝ f x‖ ≤ r) (h₂ : ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ r)
    (h : ContDiff ℝ 2 (fun y => g (f y)))
    (hd : ∀ y, HasDerivAt g (d (f y)) (f y)) (hu : HasDerivAt d u (f x))
    (a : ‖g (f x)‖ ≤ M) (b : ‖d (f x)‖ ≤ M) (c : ‖u‖ ≤ M) :
    Jet (fun y => g (f y)) x (M*(1+r)^2) := by
  have hr := (norm_nonneg _).trans h₁
  have hm := (norm_nonneg _).trans a
  have e : fderiv ℝ (fun y => g (f y)) = fun y => d (f y) • fderiv ℝ f y :=
    funext fun y => ((hd y).comp_hasFDerivAt y (d₁ hf y).hasFDerivAt).fderiv
  have h3 := mul_nonneg hm (sq_nonneg r)
  have h4 := mul_nonneg hm hr
  refine ⟨h, a.trans (by nlinarith),?_,?_⟩
  · rw [e]
    exact (norm_smul (d (f x)) (fderiv ℝ f x)).le.trans
      ((mul_le_mul b h₁ (norm_nonneg _) hm).trans (by nlinarith))
  · rw [e]
    refine (smul_est (hu.comp_hasFDerivAt x (d₁ hf x).hasFDerivAt) (d₂ hf x).hasFDerivAt).trans ?_
    have hd' := (norm_smul u (fderiv ℝ f x)).le.trans (mul_le_mul c h₁ (norm_nonneg _) hm)
    exact (add_le_add (mul_le_mul b h₂ (norm_nonneg (fderiv ℝ (fderiv ℝ f) x)) hm)
      (mul_le_mul hd' h₁ (norm_nonneg _) h4)).trans (by nlinarith)

theorem Jet.exp (hf : Jet f x r) :
    Jet (fun y => Real.exp (f y)) x (Real.exp (f x)*(1+r)^2) := by
  apply compose (d := Real.exp) hf.smooth hf.fst hf.snd hf.smooth.exp
    (fun y => Real.hasDerivAt_exp _) (Real.hasDerivAt_exp _)
  all_goals rw [Real.norm_of_nonneg (Real.exp_pos _).le]

theorem Jet.inv (hf : Jet f x r) (hp : ∀ y, 0 < f y) (hl : f x ≤ 1) :
    Jet (fun y => (f y)⁻¹) x (2*((f x)⁻¹)^3*(1+r)^2) := by
  have hn := hp x
  have ho : 1 ≤ (f x)⁻¹ := one_le_inv₀ hn |>.mpr hl
  have he : HasDerivAt (fun v : ℝ => -(v⁻¹)^2) (2*((f x)⁻¹)^3) (f x) := by
    convert ((hasDerivAt_inv hn.ne').pow 2).neg using 1
    simp only [Nat.cast_ofNat, inv_pow]; ring
  refine compose (d := fun v => -(v⁻¹)^2) hf.smooth hf.fst hf.snd
    (hf.smooth.inv (fun y => (hp y).ne')) ?_ he ?_ ?_ ?_
  · intro y; simpa only [inv_pow] using hasDerivAt_inv (hp y).ne'
  · rw [Real.norm_of_nonneg (by positivity)]
    nlinarith [pow_le_pow_right₀ ho (by decide : 1 ≤ 3)]
  · rw [norm_neg, Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [pow_le_pow_right₀ ho (by decide : 2 ≤ 3)]
  · rw [Real.norm_of_nonneg (by positivity)]


theorem Jet.sqrt (hf : Jet f x r) (hp : ∀ y, 1 ≤ f y) :
    Jet (fun y => √(f y)) x (r*(1+r)^2) := by
  have hn : ∀ y, 0 < f y := fun y => lt_of_lt_of_le zero_lt_one (hp _)
  have ho : 1 ≤ √(f x) := by simpa using Real.sqrt_le_sqrt (hp x)
  have hl := (le_abs_self _).trans (show |f x| ≤ r by simpa using hf.val)
  have hr := (hp x).trans hl
  have he : HasDerivAt (fun v : ℝ => 1 / (2*√v)) (-(1/(4*(√(f x))^3))) (f x) := by
    have hz := Real.sqrt_pos.mpr (hn x)
    convert (((Real.hasDerivAt_sqrt (hn x).ne').const_mul 2).inv (by positivity)).const_mul 1 using 1
    field_simp; ring
  refine compose hf.smooth hf.fst hf.snd (hf.smooth.sqrt (fun y => (hn y).ne'))
    (fun y => Real.hasDerivAt_sqrt (hn y).ne') he ?_ ?_ ?_
  · rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact le_trans (by nlinarith [Real.sq_sqrt (hn x).le] : √(f x) ≤ f x) hl
  · rw [Real.norm_of_nonneg (by positivity)]
    exact le_trans (one_div_le_one_div_of_le zero_lt_one (by linarith : 1 ≤ 2*√(f x)))
      (by simpa using hr)
  · rw [norm_neg, Real.norm_of_nonneg (by positivity)]
    exact le_trans (one_div_le_one_div_of_le zero_lt_one
      (by linarith [one_le_pow₀ ho (n := 3)] : 1 ≤ 4*(√(f x))^3)) (by simpa using hr)

end Regularity

end Sew

end Lift
end Vision
end BridgeSpectrum

