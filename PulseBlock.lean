import PulseFloor

/-! Simultaneous control of precision and Gaussian action by one exponential mark per block. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


def pulseSlope (n : ℕ) := pulseBeta * angularRate n / (2*n)
theorem pulseSlope_pos (hn : 3 ≤ n) : 0 < pulseSlope n := by
  have h := rate_positive hn
  have h' := pulseBeta_pos
  unfold pulseSlope
  haveI : NeZero n := ⟨by omega⟩
  positivity

def pulseAction (t : ℝ) (M : Sym) (q : Point) := quadratic (dual M) q.1 q.2 / (2*t)
def pulseMark (n : ℕ) (t : ℝ) (M : Sym) (q : Point) := pulseSlope n*t*M.det⁻¹ + pulseAction t M q
def pulseAtom (n : ℕ) (t : ℝ) (M : Sym) := ENNReal.ofReal (exp (2*(pulseSlope n*t*M.det⁻¹)))

theorem pulseAction_nn {t : ℝ} (ht : 0 < t) {M : Sym} (hm : good M)
    (hd : M.a+M.d=1) (q : Point) : 0 ≤ pulseAction t M q :=
  div_nonneg (le_trans (by positivity) (dual_lower hm hd _ _)) (by positivity)

theorem pulseMark_nn (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t) {M : Sym} (hm : good M)
    (hd : M.a+M.d=1) (q : Point) : 0 ≤ pulseMark n t M q :=
  add_nonneg (mul_nonneg (mul_pos (pulseSlope_pos hn) ht).le (inv_nonneg.mpr hm.2.2.le))
    (pulseAction_nn ht hm hd q)

theorem pulse_atom (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t) {M : Sym} (hm : good M)
    (hd : M.a+M.d=1) (q : Point) :
    ENNReal.ofReal (pulseSlope n*t) *
      (ENNReal.ofReal (exp (pulseMark n t M q)) * Sew.spatial (2*t) M q.1 q.2) ≤
      peak (2*t) * pulseAtom n t M := by
  let a := pulseSlope n*t*M.det⁻¹
  have hp := pulseSlope_pos hn
  have hu := hm.2.2
  have he : ENNReal.ofReal (exp (pulseMark n t M q)) * Sew.spatial (2*t) M q.1 q.2 =
      ENNReal.ofReal (exp a) * Sew.spatial (2*t) M 0 0 := by
    rw [Sew.spatial,Sew.spatial,mul_left_comm,mul_left_comm (ENNReal.ofReal (exp a)),
      ← ENNReal.ofReal_mul (exp_pos _).le,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add,← exp_add]
    unfold pulseMark pulseAction a
    rw [show quadratic (dual M) 0 0 = 0 by simp [quadratic],neg_zero,zero_div,add_zero,neg_div,add_neg_cancel_right]
  have h := spatial_bound (by positivity : 0 < 2*t) hm hd (0,0)
  rw [he]
  refine (mul_le_mul_left' (mul_le_mul_left' h _) _).trans ?_
  rw [show ENNReal.ofReal (pulseSlope n*t) *
      (ENNReal.ofReal (exp a)*(peak (2*t)*ENNReal.ofReal M.det⁻¹)) =
      peak (2*t) * ((ENNReal.ofReal (pulseSlope n*t)*ENNReal.ofReal M.det⁻¹)*ENNReal.ofReal (exp a))
      by ac_rfl,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul_left' (ENNReal.ofReal_le_ofReal ?_) _
  change a*exp a ≤ exp (2*a)
  rw [two_mul,exp_add]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp a]) (exp_pos _).le

theorem pulseAtom_power (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t) (M : Sym) :
    pulseAtom n t M ^ n = ENNReal.ofReal (exp (pulseBeta * speed n t * M.det⁻¹)) := by
  have h : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [pulseAtom,← ENNReal.ofReal_pow (exp_pos _).le,← Real.exp_nat_mul,speed_linear ht]
  unfold pulseSlope
  congr 2
  rw [show (n:ℝ)*(2*(pulseBeta*angularRate n/(2*n)*t*M.det⁻¹)) =
    ((2*n)*(pulseBeta*angularRate n/(2*n))) * t * M.det⁻¹ by ring,mul_div_cancel₀ _ (by positivity)]
  ring

end Roots
end MaxwellNetwork
