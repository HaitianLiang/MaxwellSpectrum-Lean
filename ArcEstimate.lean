import ArcProduct

/-! Scalar absorption for the two weighted tests. All terms involving the transverse derivative occur in a single radial expression. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


theorem arc_absorb {k L w a b f x v : ℝ} (hk : 1 ≤ k) (hl : 1 ≤ L)
    (hw : w^2 ≤ 1) (ha : (a*w^2)^2 ≤ 1) (hb : (b*w)^2 ≤ 1) :
    (w*v)^2+(w*(x-a*w^2*f))^2+(L*b*w*x)^2+(L*b*w*v)^2+
      4*L*f^2+4*L*k*(a*w^2)*f*x-2*L*(a*w^2)*(b*w^2)*f*v ≤
    k*L*(16*f^2+16*L*(v^2+x^2)) := by
  let E := v^2+x^2
  have he : 0 ≤ E := by unfold E;positivity
  have hl' : 0 ≤ L := by linarith
  have hk' : 0 ≤ k := by linarith
  have h₁ : (w*v)^2+(w*(x-a*w^2*f))^2 ≤ 2*E+2*f^2 := by
    have hm : (x-a*w^2*f)^2 ≤ 2*x^2+2*f^2 := by
      linarith only [sq_nonneg (x+a*w^2*f),mul_le_mul_of_nonneg_right ha (sq_nonneg f)]
    unfold E
    rw [mul_pow,mul_pow]
    linarith only [mul_le_mul_of_nonneg_right hw (sq_nonneg v),sq_nonneg v,
      mul_le_of_le_one_left (sq_nonneg (x-a*w^2*f)) hw,hm]
  have h₂ : (L*b*w*x)^2+(L*b*w*v)^2 ≤ L^2*E := by
    unfold E
    linarith only [mul_le_mul_of_nonneg_right hb (show 0 ≤ L^2*(v^2+x^2) by positivity)]
  have h₃ : 4*L*k*(a*w^2)*f*x ≤ 2*L*k*(f^2+E) := by
    have h : 2*(a*w^2)*f*x ≤ f^2+E := by
      unfold E
      linarith only [sq_nonneg (a*w^2*f-x),mul_le_mul_of_nonneg_right ha (sq_nonneg f),sq_nonneg v]
    linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ L*k by positivity)]
  have h₄ : -(2*L*(a*w^2)*(b*w^2)*f*v) ≤ L*(f^2+E) := by
    have h : (a*w^2*(b*w^2))^2 ≤ 1 := by
      rw [mul_pow,show b*w^2 = b*w*w by ring,mul_pow (b*w)]
      exact mul_le_one₀ ha (by positivity) (mul_le_one₀ hb (sq_nonneg w) hw)
    have h' : -(2*(a*w^2)*(b*w^2)*f*v) ≤ f^2+E := by
      unfold E
      linarith only [sq_nonneg (a*w^2*(b*w^2)*f+v),mul_le_mul_of_nonneg_right h (sq_nonneg f),sq_nonneg x]
    linarith only [mul_le_mul_of_nonneg_left h' hl']
  have hM : f^2 ≤ L*f^2 := le_mul_of_one_le_left (sq_nonneg _) hl
  have hM' : L*f^2 ≤ k*L*f^2 := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hl' hk) (sq_nonneg _)
  have hE : E ≤ L*E := le_mul_of_one_le_left he hl
  have hE' : L*E ≤ k*L*E := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hl' hk) he
  have hE'' : k*L*E ≤ k*L^2*E := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by nlinarith) hk') he
  have hE₃ : L^2*E ≤ k*L^2*E := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (sq_nonneg _) hk) he
  change _ ≤ k*L*(16*f^2+16*L*E)
  linarith only [h₁,h₂,h₃,h₄,hM,hM',hE,hE',hE'',hE₃,sq_nonneg f,he]

theorem arc_estimate {k L w a b R f x v y P Q : ℝ} (hk : 1 ≤ k) (hl : 1 ≤ L)
    (hr : 1 ≤ R) (hw : w^2*R = 1) (ha : a^2 ≤ R) (hb : b^2 ≤ R) (hd : P-Q = k*y) :
    ((0*f+w*v)^2-2*(w*f)*(L*((-k*a)*(w*x)+b*(0*x+w*P)))+
      (L*(b*(w*x)))^2+2*L*(R*(w*f)^2))+
    (((-(a/R)*w)*f+w*x)^2-2*(w*f)*((-L)*(0*(w*v)+b*((-(a/R)*w)*v+w*Q)))+
      ((-L)*(b*(w*v)))^2+2*L*(R*(w*f)^2)) + k*L*(2*w^2*f*(a*x+b*y)) ≤
    k*L*(16*f^2+16*L*(v^2+x^2)) := by
  have hx : w^2 ≤ 1 := (le_mul_of_one_le_right (sq_nonneg _) hr).trans_eq hw
  have hy : (b*w)^2 ≤ 1 := by
    rw [mul_pow,mul_comm]
    exact (mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans_eq hw
  have hz : (a*w^2)^2 ≤ 1 := by
    rw [show a*w^2=a*w*w by ring,mul_pow]
    refine mul_le_one₀ ?_ (sq_nonneg w) hx
    rw [mul_pow,mul_comm]
    exact (mul_le_mul_of_nonneg_left ha (sq_nonneg _)).trans_eq hw
  have he : a/R = a*w^2 := by rw [div_eq_iff (by linarith : R ≠ 0),mul_assoc,hw,mul_one]
  refine le_trans (le_of_eq ?_) (arc_absorb (f := f) (v := v) (x := x) hk hl hx hz hy)
  rw [he]
  linear_combination -2*L*b*w^2*f*hd + 4*L*f^2*hw

end Roots
end MaxwellNetwork
