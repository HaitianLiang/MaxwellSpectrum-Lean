import ArcSlope

/-! A horizontal integration estimate for the true midpoint law, obtained without differentiating the spatial densities. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


def arcForm (hn : 3 ≤ n) (C : ℝ) (u : Dir n) (f g : Full n → ℝ) (z : Full n) :=
  arcD hn u f z ^ 2 - 2*f z*arcD hn u g z + g z ^ 2 + 2*C*(pulseSize z.2*f z^2)

def arcQ (hn : 3 ≤ n) (C : ℝ) (u : Dir n) (f g : Full n → ℝ) (s : ℝ) (z : Full n) :=
  arcDiff hn u f s z ^ 2 -
    (f (arcFlow hn s u z)+f (arcFlow hn (-s) u z))*arcDiff hn u g s z +
    ((g (arcFlow hn s u z)+g (arcFlow hn (-s) u z))/2)^2 +
    C*(pulseSize z.2*arcPlus hn u f g s z*arcPlus hn u f g s z +
      pulseSize z.2*arcPlus hn u f g (-s) z*arcPlus hn u f g (-s) z)

theorem arc_quotient {s : ℝ} (hs : s ≠ 0) (F G A B R C : ℝ) :
    ((F-G)/(2*s))^2-(F+G)*((A-B)/(2*s))+((A+B)/2)^2+
      C*(R*(F+s*A)*(F+s*A)+R*(G+ -s*B)*(G+ -s*B)) =
    (4*s^2)⁻¹*((G+s*B)^2+(F+ -s*A)^2+C*(2*s)^2*(R*((F+s*A)^2+(G+ -s*B)^2))-
      2*((F+s*A)*(G+ -s*B))) := by
  field_simp;ring

theorem arc_q_nonneg (hn : 3 ≤ n) {T : ℝ} (ht : 0 < T) (hu : T/2 ≤ 1) (hv : speed n (T/2) ≤ 1)
    {f g : Full n → ℝ} (hf : testClass f) (hg : testClass g) (u : Dir n) {s : ℝ} (hs : s ≠ 0) :
    0 ≤ ∫ z, arcQ hn (arcPenalty n (T/2)) u f g s z.val ∂maxwellMeasure hn T := by
  have h := arc_law hn ht hu hv (arc_plus_test hn hf hg u s) (arc_plus_test hn hf hg u (-s)) (2*s) u
  have he (z : Full n) : arcFlow hn s u (arcFlow hn (-(2*s)) u z) = arcFlow hn (-s) u z := by
    rw [arc_flow_add,show -(2*s)+s = -s by ring]
  have he' (z : Full n) : arcFlow hn (-s) u (arcFlow hn (2*s) u z) = arcFlow hn s u z := by
    rw [arc_flow_add,show 2*s+ -s = s by ring]
  simp only [arcQ,arcDiff,arcPlus,arc_quotient hs,integral_const_mul]
  apply mul_nonneg (by positivity)
  simpa only [arcPlus,arcRemainder,he,he'] using h

theorem arc_weak (hn : 3 ≤ n) {T : ℝ} (ht : 0 < T) (hu : T/2 ≤ 1) (hv : speed n (T/2) ≤ 1)
    {f g : Full n → ℝ} (hf : testClass f) (hg : testClass g) (u : Dir n) :
    0 ≤ ∫ z, arcForm hn (arcPenalty n (T/2)) u f g z.val ∂maxwellMeasure hn T := by
  let C := arcPenalty n (T/2)
  have hf' := arc_translated hn hf u
  have hg' := arc_translated hn hg u
  have ha := arc_plus_limit hn hf hg u
  have hh := ((((arc_diff_limit hn hf u).sq.sub
    ((hf'.add hf'.rev).mul (arc_diff_limit hn hg u))).add
    (((hg'.add hg'.rev).const_mul (1/2)).sq)).add ((ha.add ha.rev).const_mul C))
  have hl : ArcLimit (arcQ hn C u f g) (arcForm hn C u f g) := by
    convert hh using 1
    · funext s z;unfold arcQ; ring
    · funext z;unfold arcForm; ring
  exact hl.integral_nonneg hn ht (fun _ hs => arc_q_nonneg hn ht hu hv hf hg u hs)

end Roots
end MaxwellNetwork
