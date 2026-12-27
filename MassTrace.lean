import MassFubini

/-! Trace estimate on the closed form. Interior gradients are evaluated before passing to the closure. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


open Metric

theorem trace_core (hn : 3 ≤ n) {T η l r H d a b : ℝ}
    (ht : 0 < T) (hu : speed n (T/2) ≤ 1) (he : 0 < η) (he' : η ≤ 1)
    (hs : T/2 ≤ η) (ha : l = (1-η)*actionMin n)
    {i j : Fin n} (hr : d ≤ r)
    (hc : ∀ s ∈ Set.Icc (0:ℝ) 1, ∃ k : Fin n, ∀ x ∈ ball (0:Coord n) d, routeCost i j k (x,s) ≤ H)
    {w : Physical hn T} (hi : boundaryData hn r i a w) (hj : boundaryData hn r j b w)
    {v : Jet hn T} (hv : v ∈ coreSet hn T) :
    channelFactor n T H * (ENNReal.ofReal ((a-b)^2) * patchLaw n (T/2) d Set.univ) ≤
      9 * (channelCeiling n T η l * ENNReal.ofReal (2*(jetCost hn v + ‖valueMap hn T v - w‖^2))) := by
  obtain ⟨f,hf,hw⟩ := hv
  let g := routeFee hn r f i j a b
  have hg := route_fee_meas hn r hf i j a b
  let G := fun (z : Cover n) (s : ℝ) => g (quotientPoint (passage i j z.1 z.2 s))
  have hm : Measurable (Function.uncurry G) := by
    have hh : Continuous (fun z : Cover n × ℝ => z.1.1 + route i j z.2) := by unfold route; fun_prop
    exact hg.comp ((project_meas.comp hh.measurable).prodMk measurable_fst.snd)
  haveI : IsFiniteMeasure (patchLaw n (T/2) d) :=
    ⟨by rw [patch_total]; exact ENNReal.mul_lt_top (measure_lt_top _ _) measure_ball_lt_top⟩
  apply segment_average hm
  · filter_upwards [patch_in n (T/2) d] with z hz
    exact traverse hn hf i j a b (ball_subset_ball hr hz) z.2
  intro s hs'
  obtain ⟨k,hk⟩ := hc s hs'
  unfold G
  rw [patch_route i j s _ _ hg]
  exact (channel_bound hn ht hu he he' hs ha k _ (route_sum i j s) hk hg).trans
    (mul_le_mul_left' (route_fee_bound hn ht hf hw hi hj) _)

theorem trace_form (hn : 3 ≤ n) {T η l r H d a b : ℝ}
    (ht : 0 < T) (hu : speed n (T/2) ≤ 1) (he : 0 < η) (he' : η ≤ 1)
    (hs : T/2 ≤ η) (ha : l = (1-η)*actionMin n)
    {i j : Fin n} (hr : d ≤ r)
    (hc : ∀ s ∈ Set.Icc (0:ℝ) 1, ∃ k : Fin n, ∀ x ∈ ball (0:Coord n) d, routeCost i j k (x,s) ≤ H)
    {v : formDomain hn T} (hi : boundaryData hn r i a (inclusion hn T v))
    (hj : boundaryData hn r j b (inclusion hn T v)) :
    (channelFactor n T H).toReal * ((a-b)^2 * (patchLaw n (T/2) d).real Set.univ) ≤
      18 * (channelCeiling n T η l).toReal * energy (inclusion hn T) v := by
  let w := inclusion hn T v
  have hx : (channelCeiling n T η l) < ⊤ := ENNReal.mul_lt_top (prefloor_finite n _)
    (ENNReal.mul_lt_top (angularLoss_finite hn _) ENNReal.ofReal_lt_top)
  let L := (channelFactor n T H).toReal * ((a-b)^2 * (patchLaw n (T/2) d).real Set.univ)
  let C := 18 * (channelCeiling n T η l).toReal
  have h := extend_test hn (a := fun _ => L)
    (b := fun z => C * (jetCost hn z + ‖valueMap hn T z - w‖^2))
    continuous_const (by have := cost_continuous hn T; fun_prop) (by
      intro z hz
      have h₁ := trace_core hn ht hu he he' hs ha hr hc hi hj hz
      have h₂ := ENNReal.toReal_mono (ENNReal.mul_lt_top (by norm_num : (9:ℝ≥0∞) < ⊤)
        (ENNReal.mul_lt_top hx ENNReal.ofReal_lt_top)).ne h₁
      have hp : 0 ≤ jetCost hn z := sum_nonneg fun _ _ => sq_nonneg _
      simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg _),ENNReal.toReal_ofNat,
        ENNReal.toReal_ofReal (show 0 ≤ 2*(jetCost hn z + ‖valueMap hn T z - inclusion hn T v‖^2) by positivity)] at h₂
      exact h₂.trans (le_of_eq (by unfold C w; ring))) v
  have hw : valueMap hn T v.val = w := rfl
  rw [hw,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero] at h
  rw [energy_formula]
  exact h

end Roots
end MaxwellNetwork
