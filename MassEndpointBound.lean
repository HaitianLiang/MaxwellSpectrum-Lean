import MassSplit

/-! Separate estimates at the well and in the interior for a comparison value in L². No regularity of the comparison value is required. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


open Metric

def discount (T : ℝ) := exp (-(1/4)/T)

theorem center_cost {H : ℝ} (hH : actionMin n + 1/4 < H) :
    ∃ d : ℝ, 0 < d ∧ ∀ i : Fin n, ∀ x ∈ ball (0:Coord n) d,
      lengthSq (x+halfRay i) + lengthSq (ray i - (x+halfRay i)) ≤ H-1/4 := by
  have hc : Continuous (fun x : Coord n => actionMin n + 2 * lengthSq x) := by unfold lengthSq; fun_prop
  have h : actionMin n + 2 * lengthSq (0:Coord n) < H-1/4 := by
    simp only [lengthSq,Pi.zero_apply,zero_pow (by decide : 2 ≠ 0),sum_const_zero]
    linarith
  obtain ⟨d,hd,hb⟩ := Metric.mem_nhds_iff.mp ((isOpen_lt hc continuous_const).mem_nhds h)
  refine ⟨d,hd,fun i x hx => ?_⟩
  rw [len_mid,ray_length,show halfway (ray i) = halfRay i from rfl,add_sub_cancel_right]
  exact le_of_lt (hb hx)

theorem discount_identity (n : ℕ) (T H : ℝ) :
    channelFactor n T H = ENNReal.ofReal (discount T) * channelFactor n T (H-1/4) := by
  have h : exp (-H/T) = discount T * exp (-(H-1/4)/T) := by
    rw [discount,← exp_add]
    congr 1
    ring
  unfold channelFactor
  rw [h,ENNReal.ofReal_mul (show 0 ≤ discount T from (exp_pos _).le)]
  ac_rfl

def endPenalty (r : ℝ) (f : Full n → ℝ) (i : Fin n) (a : ℝ) (z : Cover n) :=
  boxFee r f i a (quotientPoint (z.1+halfRay i,z.2))

theorem end_penalty_meas (hn : 3 ≤ n) (r : ℝ) {f : Full n → ℝ} (hf : testClass f)
    (i : Fin n) (a : ℝ) : Measurable (endPenalty r f i a) :=
  (box_fee_meas hn r hf i a).comp
    ((project_meas.comp (measurable_fst.add_const (halfRay i))).prodMk measurable_snd)

theorem end_penalty_bound (hn : 3 ≤ n) {T η l r H d a : ℝ}
    (ht : 0 < T) (hu : speed n (T/2) ≤ 1) (he : 0 < η) (he' : η ≤ 1)
    (hs : T/2 ≤ η) (ha : l = (1-η)*actionMin n)
    (hc : ∀ i : Fin n, ∀ x ∈ ball (0:Coord n) d,
      lengthSq (x+halfRay i) + lengthSq (ray i - (x+halfRay i)) ≤ H-1/4)
    {i : Fin n} {w : Physical hn T} (hi : boundaryData hn r i a w)
    {f : Full n → ℝ} (hf : testClass f) {v : Jet hn T}
    (hv : ∀ u, ∀ᵐ x ∂maxwellMeasure hn T, v u x = component hn f x u) :
    channelFactor n T H * (∫⁻ z, endPenalty r f i a z ∂patchLaw n (T/2) d) ≤
      channelCeiling n T η l * ENNReal.ofReal (2 * (jetCost hn v + discount T * ‖valueMap hn T v - w‖^2)) := by
  have h := channel_bound hn ht hu he he' hs ha i (halfRay i) (half_sum i) (hc i) (box_fee_meas hn r hf i a)
  have hq := end_penalty_meas hn r hf i a
  rw [discount_identity,patchLaw,lintegral_prod _ hq.aemeasurable,mul_assoc]
  refine (mul_le_mul_left' (h.trans (mul_le_mul_left' (box_fee_le hn (hv none) hi) _)) _).trans ?_
  rw [mul_left_comm,← ENNReal.ofReal_mul (show 0 ≤ discount T from (exp_pos _).le)]
  have hp : 0 ≤ jetCost hn v := sum_nonneg fun _ _ => sq_nonneg _
  exact mul_le_mul_left' (ENNReal.ofReal_le_ofReal (by
    linarith [mul_nonneg (show 0 ≤ discount T from (exp_pos _).le) (sq_nonneg (‖valueMap hn T v - w‖))])) _

end Roots
end MaxwellNetwork
