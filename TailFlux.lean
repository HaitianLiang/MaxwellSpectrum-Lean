import Flux

/-! Integrate the pointwise criterion and extend it by closure. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
open Pair.Rotating

open Pair

variable {X : Type*} [MeasurableSpace X] {ν : Measure X}

def restrictValue (D : Set X) (f : Lp ℝ 2 ν) : Lp ℝ 2 (ν.restrict D) :=
  ((Lp.memLp f).restrict D).toLp _

theorem restrict_ae (D : Set X) (f : Lp ℝ 2 ν) :
    (restrictValue D f : X → ℝ) =ᵐ[ν.restrict D] f :=
  ((Lp.memLp f).restrict D).coeFn_toLp

theorem restriction_contraction (D : Set X) : LipschitzWith 1
    (restrictValue D : Lp ℝ 2 ν → Lp ℝ 2 (ν.restrict D)) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro f g
  simp only [NNReal.coe_one,one_mul,dist_eq_norm]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [l2_square,l2_square]
  refine le_trans (le_of_eq (integral_congr_ae ?_))
    (setIntegral_le_integral (s := D) (Lp.memLp (f-g)).integrable_sq
      (Eventually.of_forall fun _ => sq_nonneg _))
  filter_upwards [Lp.coeFn_sub (restrictValue D f) (restrictValue D g),
    restrict_ae D f,restrict_ae D g,ae_restrict_of_ae (Lp.coeFn_sub f g)] with x he hf hg h
  simp only [he,h,Pi.sub_apply,hf,hg]

theorem squareOn_continuous (D : Set X) : Continuous (squareOn D : Lp ℝ 2 ν → ℝ) := by
  have h : (squareOn D : Lp ℝ 2 ν → ℝ) = fun f => ‖restrictValue D f‖^2 := by
    funext f
    rw [l2_square]
    exact integral_congr_ae ((restrict_ae D f).symm.mono fun _ hx => congrArg (fun t : ℝ => t^2) hx)
  rw [h]
  exact (restriction_contraction D).continuous.norm.pow 2

namespace Flux
variable {K : Kernel Pose} {p : Parameters K} {D : Set Pose} {C : ℝ}
    (A : Flux p D C) (hvol : K.vol = (volume : Measure Pose).restrict fundamental)
    (hK : SmoothKernel K)

include A in
theorem smooth_tail (hc : 0 ≤ C) (hD : MeasurableSet D) (f : smooth) :
    squareOn D ((frame hvol hK p).eval f) ≤ C*p.T*‖(frame hvol hK p).eval f‖^2 +
      C*√(‖(frame hvol hK p).eval f‖^2 * dirichlet p f) := by
  let F := frame hvol hK p
  have hf := (mem_value (law_chart hvol p) f).integrable_sq
  have hi := hf.const_mul (C*p.T)
  have hm := A.mixed_int hvol hK f
  have hd := A.deriv_int hvol hK f
  have hs := hi.add (hm 0)
  have ht := hs.add (hm 1)
  have hu := ht.sub (hd 0)
  have he := integral_mono (hf.indicator hD) (hu.sub (hd 1)) (A.pointwise f)
  rw [integral_indicator hD] at he
  rw [integral_sub' hu (hd 1),integral_sub' ht (hd 0),integral_add' hs (hm 1),
    integral_add' hi (hm 0),integral_const_mul,A.zero_integral hvol,A.zero_integral hvol,
    sub_zero,sub_zero] at he
  have hv : (F.eval f : Pose → ℝ) =ᵐ[p.law] f.val := (mem_value (law_chart hvol p) f).coeFn_toLp
  have hv' : (fun x => (F.eval f x)^2) =ᵐ[p.law] fun x => f.val x^2 :=
    hv.mono fun _ hx => congrArg (fun a : ℝ => a^2) hx
  change squareOn D (F.eval f) ≤ C*p.T*‖F.eval f‖^2+C*√(‖F.eval f‖^2*dirichlet p f)
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _),squareOn,
    integral_congr_ae (ae_restrict_of_ae hv')]
  rw [← integral_congr_ae hv',← l2_square] at he
  have h0 := A.mixed_bound hvol hK hc f 0
  have h1 := A.mixed_bound hvol hK hc f 1
  unfold F at *
  linarith only [he,h0,h1]

include A in
theorem tail (hc : 0 ≤ C) (hD : MeasurableSet D) (x : (frame hvol hK p).domain) :
    squareOn D ((frame hvol hK p).evaluation x) ≤ C*p.T*‖(frame hvol hK p).evaluation x‖^2 +
      C*√(‖(frame hvol hK p).evaluation x‖^2*∑ i, ‖(frame hvol hK p).derivative i x‖^2) := by
  let F := frame hvol hK p
  let P := fun x : F.domain => squareOn D (F.evaluation x) ≤ C*p.T*‖F.evaluation x‖^2 +
      C*√(‖F.evaluation x‖^2*∑ i, ‖F.derivative i x‖^2)
  refine F.test_dense.induction_on (p := P) x ?_ ?_
  · unfold P
    have h₁ (y : F.domain) : (∑ i, ‖F.derivative i y‖^2) = ‖y‖^2 - ‖F.evaluation y‖^2 := by
      rw [F.graph_norm, add_sub_cancel_left]
    simp_rw [h₁]
    exact isClosed_le ((squareOn_continuous D).comp F.evaluation.continuous) (by fun_prop)
  · intro f
    have he := A.smooth_tail hvol hK hc hD f
    rw [dirichlet_eq (hvol := hvol) (p.regular hvol hK)] at he
    simp only [P,Core.test_value,Core.test_derivative]
    exact he

end Flux

end Lift
end Vision
end BridgeSpectrum

