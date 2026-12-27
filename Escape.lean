import RadialWeight

/-! The tail proposition follows from radial decay and first horizontal score bounds. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
open Pair.Rotating

namespace Radial

def tailFactor (H : ℝ) := 4*(H+4)
theorem factor_ge {H : ℝ} (hh : 0 ≤ H) : 2 ≤ tailFactor H := by unfold tailFactor; linarith

variable {K : Kernel Pose} {p : Parameters K} {H : ℝ}

namespace Scores
variable (A : Scores p H)
include A

theorem across_bound (ht : p.T ≤ 1) (x : Pose) (i : Fin 2) :
    |across x| * |differentiate i (scalar p) x| ≤ (H+2)*p.density x := by
  have hs := size_pos x
  have hw := p.density_pos x
  have h : size x * |differentiate i (scalar p) x| ≤ (H+2)*√(size x)*p.density x := by
    rw [← abs_of_pos hs,← abs_mul,abs_of_pos hs,differentiate,A.differential]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos p.time,abs_of_pos (scalar_pos x)]
    have hb := mul_le_mul (scalar_bound ht x) (dir_size x i) (abs_nonneg _) hw.le
    unfold differentiate at hb
    have hc := A.horizontal x i
    unfold differentiate at hc
    linarith only [hb,hc]
  refine (mul_le_mul_of_nonneg_right (projections x).2 (abs_nonneg _)).trans ?_
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr hs)
  rw [← mul_assoc,mul_self_sqrt hs.le]
  exact h.trans (le_of_eq (by ring))

theorem divergence (hh : 0 ≤ H) (x : Pose) :
    differentiate 0 (first (scalar p)) x + differentiate 1 (second (scalar p)) x +
      outside.indicator (fun _ => (1:ℝ)) x * p.density x ≤ tailFactor H*p.T*p.density x := by
  have hw := p.density_pos x
  have hs := size_pos x
  have ha : outside.indicator (fun _ => (1:ℝ)) x * size x ≤ 2*(size x-1) := by
    by_cases hx : x ∈ outside
    · rw [indicator_of_mem hx]; linarith only [show 2 ≤ size x from hx]
    · rw [indicator_of_not_mem hx]; linarith only [size_ge x]
  have hr : 0 ≤ fderiv ℝ size x (ray x) := by
    rw [size_diff]
    unfold ray
    dsimp
    nlinarith [sq_nonneg x.1,sq_nonneg x.2.1]
  have hv : fderiv ℝ (scalar p) x (ray x) +
      outside.indicator (fun _ => (1:ℝ)) x * p.density x ≤ 0 := by
    apply le_of_mul_le_mul_left _ hs
    linarith only [A.differential x (ray x),A.radial x,mul_le_mul_of_nonneg_right ha hw.le,
      mul_nonneg (scalar_pos (p := p) x).le hr]
  rw [divergence_eq A.regular]
  have hg : scalar p x ≤ p.T*p.density x := by
    simpa only [scalar_eq] using (le_mul_of_one_le_right
      (scalar_pos (p := p) x).le (size_ge x))
  linarith only [hv,hg,mul_le_mul_of_nonneg_right (factor_ge hh) (mul_pos p.time hw).le]

def flux (A : Scores p H) (hK : SmoothKernel K) (ht : p.T ≤ 1) (hh : 0 ≤ H) :
    Flux p outside (tailFactor H) where
  J i := if i = 0 then first (scalar p) else second (scalar p)
  C1 := by
    intro i; split
    · exact (regular_components A.regular).1
    · exact (regular_components A.regular).2
  periodic := by
    apply second_period A.regular
    intro x
    unfold scalar
    rw [(p.weight hK).period]; rfl
  bound := by
    intro i x
    have hw := p.density_pos x
    split
    · rw [first_eq A.regular]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul,abs_mul,abs_of_pos (scalar_pos x),abs_of_pos (by norm_num : (0:ℝ)<2),
        abs_mul]
      unfold tailFactor
      linarith only [scalar_along ht x,A.across_bound ht x 1]
    · rw [second_eq A.regular,abs_mul]
      unfold tailFactor
      linarith only [A.across_bound ht x 0,hw]
  divergence := A.divergence hh

theorem tail (hvol : K.vol = (volume : Measure Pose).restrict fundamental)
    (hK : SmoothKernel K) (ht : p.T ≤ 1) (hh : 0 ≤ H) (x : (frame hvol hK p).domain) :
    squareOn outside ((frame hvol hK p).evaluation x) ≤
      tailFactor H*p.T*‖(frame hvol hK p).evaluation x‖^2 +
      tailFactor H*√(‖(frame hvol hK p).evaluation x‖^2*∑ i, ‖(frame hvol hK p).derivative i x‖^2) :=
  (A.flux hK ht hh).tail hvol hK (by linarith [factor_ge hh]) borel x

end Scores

end Radial

end Lift
end Vision
end BridgeSpectrum

