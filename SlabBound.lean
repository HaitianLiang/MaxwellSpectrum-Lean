import Landing

/-! Replace endpoint trace assumptions by scalar lower bounds for the mass on two sides of a strip. -/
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

variable {K : Kernel Pose} (p : Parameters K) (f : smooth) (u v : ℝ)
    (hK : SmoothKernel K) {q : Point} {w τ a b δ : ℝ}

def separated (q : Point) (w τ a b : ℝ) (s : Bool) : Prop :=
  w = 0 ∨ ∃ x y, x < y ∧ landing p q w τ a x s ∧ landing p q w τ y b (!s)

theorem trace_algebra (hw : 0 ≤ w) (hδ : 0 < δ) {x y m n E A : ℝ}
    (h₁ : w*(x-m)^2 ≤ A) (h₂ : w*(y-n)^2 ≤ A)
    (h₃ : w*(y-x)^2 ≤ E) :
    δ*(n-m)^2*w ≤ δ*(1+δ)*E + 4*(1+δ)*A := by
  have h := mul_le_mul_of_nonneg_right (difference_sq hδ (y-x) (n-m)) hw
  have h' : w*(y-x-(n-m))^2 ≤ 4*A := by
    linarith only [h₁,h₂,mul_nonneg hw (sq_nonneg ((x-m)+(y-n)))]
  linear_combination h + (1+δ)*h' + δ*(1+δ)*h₃

include hK

theorem sub_resistance (q : Point) {x y : ℝ} (hax : a ≤ x) (hxy : x < y)
    (hyb : y ≤ b) : (resistance p q a b)⁻¹ ≤ (resistance p q x y)⁻¹ := by
  have hc := ((p.weight hK).C1.continuous.comp (pose_cont q)).inv₀
    (fun z => (p.density_pos (pose q z)).ne')
  rw [← one_div (resistance p q a b)]
  exact one_div_le_one_div_of_le (resistance_pos p hK q hxy)
    (intervalIntegral.integral_mono_interval hax hxy.le hyb (Eventually.of_forall
      fun _ => (inv_pos.mpr (p.density_pos _)).le) (hc.intervalIntegrable _ _)) |>.trans_eq
        (by rw [one_div])

theorem strip_slab (hi : IntegrableOn (fun x => slabCost p f u v (pose q x)) (Ico 0 π))
    (ht : 0 ≤ τ) (hδ : 0 < δ) (hab : a < b)
    (hw : 0 ≤ w) (hm : w ≤ (resistance p q a b)⁻¹)
    {s : Bool} (h : separated p q w τ a b s) :
    δ*(u-v)^2*w ≤ δ*(1+δ)*(∫ x in a..b, vEnergy p f (pose q x)) +
      4*(1+δ)*(τ*alongCost p f u v q) := by
  have hp (x : ℝ) : 0 ≤ vEnergy p f (pose q x) := mul_nonneg (p.density_pos _).le (sq_nonneg _)
  rcases h with h|⟨x,y,hxy,hf,hg⟩
  · rw [h,mul_zero]
    have h₁ := along_nn p f u v q
    have h₂ : 0 ≤ ∫ x in a..b, vEnergy p f (pose q x) :=
      intervalIntegral.integral_nonneg hab.le fun x _ => hp x
    positivity
  obtain ⟨r,t,har,hrt,htb,h₁,h₂⟩ := landing_pair p f u v hK hi ht hxy hf hg
  have hb : w*(f.val (pose q t)-f.val (pose q r))^2 ≤
      ∫ x in a..b, vEnergy p f (pose q x) := by
    refine le_trans ?_ ((line_inequality p f hK q hrt).trans
      (intervalIntegral.integral_mono_interval har hrt.le htb
        (Eventually.of_forall hp) (((vertical_cont p f hK).comp (pose_cont q)).intervalIntegrable _ _)))
    rw [lineCost,div_eq_mul_inv,mul_comm w]
    exact mul_le_mul_of_nonneg_left (hm.trans (sub_resistance p hK q har hrt htb)) (sq_nonneg _)
  have he := trace_algebra hw hδ h₁ h₂ hb
  cases s
  · exact he
  · simpa only [if_true,sub_sq_comm v u] using he

end Trial
end Lift
end Vision
end BridgeSpectrum
