import ArcWeights

/-! Product rules for the horizontal form with weighted tests. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


theorem arc_w_v (hn : 3 ≤ n) (x : Cover n) (i : Fin n) :
    HasDerivAt (fun s => arcW (arcFlow hn s (.inl i) (quotientPoint x))) 0 0 := by
  simp only [arc_flow_lift,arcW,quotientPoint,runField]
  exact hasDerivAt_const (0:ℝ) (√(pulseSize x.2))⁻¹

theorem arc_w_scalar {R : ℝ} (hr : 0 < R) (a : ℝ) :
    HasDerivAt (fun s : ℝ => (√(R+(2*s*a+s^2)))⁻¹) (-(a/R)*(√R)⁻¹) 0 := by
  have hd : HasDerivAt (fun s : ℝ => R+(2*s*a+s^2)) (2*a) 0 := by
    simpa using ((((hasDerivAt_id' (0:ℝ)).const_mul 2).mul_const a).add
      ((hasDerivAt_id' (0:ℝ)).pow 2)).const_add R
  have hx : R+(2*0*a+0^2) ≠ 0 := by simpa using hr.ne'
  have hy := (hd.sqrt hx).inv (by simpa using (sqrt_pos.mpr hr).ne')
  simp [sq_sqrt hr.le] at hy
  rw [show -(a/R)*(√R)⁻¹ = -(2*a/(2*√R))/R by ring]
  exact hy

theorem arc_w_x (hn : 3 ≤ n) (x : Cover n) (i : Fin n) :
    HasDerivAt (fun s => arcW (arcFlow hn s (.inr i) (quotientPoint x)))
      (-(arcA x i / pulseSize x.2)*arcW (quotientPoint x)) 0 := by
  let R := pulseSize x.2
  let a := arcA x i
  have hr : 0 < R := lt_of_lt_of_le zero_lt_one (pulseSize_ge hn _)
  simp only [arc_flow_lift]
  simp only [arcW,quotientPoint,arc_size_move]
  exact arc_w_scalar hr a

variable {f : Full n → ℝ}

theorem arc_hd_zero (hn : 3 ≤ n) (hf : testClass f) (u : Dir n) (z : Full n) :
    HasDerivAt (fun s => f (arcFlow hn s u z)) (arcD hn u f z) 0 := by
  simpa only [arc_flow_zero] using arc_flow_deriv hn hf u z 0

theorem arc_F_diff (hn : 3 ≤ n) (hf : testClass f) (x : Cover n) (u : Dir n) {d : ℝ}
    (hd : HasDerivAt (fun s => arcW (arcFlow hn s u (quotientPoint x))) d 0) :
    arcD hn u (arcF f) (quotientPoint x) =
      d*f (quotientPoint x)+arcW (quotientPoint x)*arcD hn u f (quotientPoint x) := by
  simpa only [arc_flow_zero] using (hd.mul (arc_hd_zero hn hf u (quotientPoint x))).deriv

theorem arc_H_diff (hn : 3 ≤ n) (hf : testClass f) (L : ℝ) (x : Cover n) (i : Fin n)
    (u v : Dir n) {d c : ℝ} (hd : HasDerivAt (fun s => arcW (arcFlow hn s u (quotientPoint x))) d 0)
    (hc : HasDerivAt (fun s => arcCross hn i (arcFlow hn s u (quotientPoint x))) c 0) :
    let z := quotientPoint x
    arcD hn u (arcH hn L i v f) z =
      L*(c*(arcW z*arcD hn v f z)+arcB x i*(d*arcD hn v f z+arcW z*arcD hn u (arcD hn v f) z)) := by
  simpa only [arc_flow_zero,arc_cross_lift] using
    ((hc.mul (hd.mul (arc_hd_zero hn (arc_D_test hn hf v) u (quotientPoint x)))).const_mul L).deriv

theorem arc_w_square (hn : 3 ≤ n) (z : Full n) :
    arcW z^2*pulseSize z.2 = 1 := by
  have hr : 0 < pulseSize z.2 := zero_lt_one.trans_le (pulseSize_ge hn _)
  rw [arcW,inv_pow,sq_sqrt hr.le,inv_mul_cancel₀ hr.ne']

end Roots
end MaxwellNetwork
