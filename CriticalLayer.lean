import CriticalStrip

/-! Fubini estimate for a moving gate of full angular width O(T). -/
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

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  (B : PinnedGaussian μ) {T R C r : ℝ}

def sliceCost (T C : ℝ) := C/weightAt (T/2) * ((√(π*T))⁻¹*freqFactor)

theorem slice_pos (ht : 0 < T) (hc : 0 < C) : 0 < sliceCost T C :=
  mul_pos (div_pos hc (weight_pos (half_pos ht))) (mul_pos (by positivity) freq_pos)

theorem slice_ceiling (ht : 0 < T) (hu : T ≤ 1) {x a b : ℝ}
    (h : ∀ q, series B T a x q ≤ ENNReal.ofReal (C/weightAt (T/2))) :
    (∫⁻ q : Point, series B T a x q * series B T b x q) ≤ ENNReal.ofReal (sliceCost T C) := by
  have he := kernel_sum (half_pos ht) (by linarith) (x-b)
  rw [show 2*(T/2) = T by ring] at he
  calc
    _ ≤ ∫⁻ q : Point, ENNReal.ofReal (C/weightAt (T/2)) * series B T b x q :=
      lintegral_mono fun q => mul_le_mul_right' (h q) _
    _ ≤ _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,slice B ht,sliceCost,
        ENNReal.ofReal_mul' (mul_pos (by positivity : 0 < (√(π*T))⁻¹) freq_pos).le]
      exact mul_le_mul_left' he _

theorem slice_layer (hB : BridgeLaw B) (ht : 0 < T) (hu : T ≤ 1) (hr : |r| ≤ R)
    (hc : ∀ u ∈ Icc (-(2*(1+R))) (2*(1+R)), centerMass B (T/2) u ≤ C)
    {x : ℝ} (hx : x ∈ region T) :
    (∫⁻ q : Point, series B T 0 x q * series B T (π/2-T*r) x q) ≤
      ENNReal.ofReal (sliceCost T C) := by
  rcases gate_alternative ht hr hx with h|⟨n,h⟩
  · apply slice_ceiling B ht hu
    simpa only [show 2*(T/2) = T by ring] using shifted_peak B hB (half_pos ht) hc 0 h
  · simp_rw [mul_comm (series B T 0 x _)]
    apply slice_ceiling B ht hu
    simpa only [show 2*(T/2) = T by ring] using shifted_peak B hB (half_pos ht) hc n h

set_option maxHeartbeats 600000 in
theorem moving_weight (hB : BridgeLaw B) (h : Twice B)
    (ht : 0 < T) (hu : T ≤ 1) (hr : |r| ≤ R) (hC : 0 < C)
    (hc : ∀ u ∈ Icc (-(2*(1+R))) (2*(1+R)), centerMass B (T/2) u ≤ C) :
    (∫⁻ z in thin T, (explicitKernel B h).weight T origin (target (π/2-T*r)) z ∂base).toReal ≤
      sliceCost T C * (6*T) := by
  let K := explicitKernel B h
  let d := π/2-T*r
  have hv : K.vol = (volume : Measure Pose).restrict fundamental := rfl
  let F := fun x : ℝ => ∫⁻ q : Point, tag (slender T) x * K.weight T origin (target d) (pose q x)
  have he := Sew.tagged_integral (K := K) hv ht d (slender_meas T)
  rw [show angularSet (slender T) = thin T by rfl, show K.vol = base from rfl] at he
  let P := ENNReal.ofReal (sliceCost T C)
  have hb : (∫⁻ x in Ico 0 π, F x) ≤ P * ENNReal.ofReal (6*T) := by
    calc
      _ ≤ ∫⁻ x in Ico 0 π, (region T).indicator (fun _ => P) x := by
        refine setLIntegral_mono' measurableSet_Ico ?_
        intro x hx
        by_cases hs : x ∈ slender T
        · have hm := cover_windows T (show x ∈ slender T ∩ Ico 0 π from ⟨hs,hx⟩)
          rw [indicator_of_mem hm]
          simp only [F,tag,indicator_of_mem hs,one_mul,Kernel.weight,show origin = target 0 from rfl]
          change (∫⁻ q : Point, transition B (T/2) (target 0) (pose q x) *
            transition B (T/2) (target d) (pose q x)) ≤ P
          simp only [series_chart]
          exact slice_layer B hB ht hu hr hc hm
        · simp [F,tag,indicator_of_not_mem hs]
      _ ≤ ∫⁻ x, (region T).indicator (fun _ => P) x := setLIntegral_le_lintegral _ _
      _ ≤ _ := by
        rw [lintegral_indicator_const (region_meas T)]
        exact mul_le_mul_left' (region_volume ht.le) _
  unfold P at hb
  rw [← ENNReal.ofReal_mul (slice_pos ht hC).le] at hb
  change (∫⁻ z in thin T, K.weight T origin (target d) z ∂base).toReal ≤ _
  rw [he]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans
    (ENNReal.toReal_ofReal (mul_pos (slice_pos ht hC) (by positivity)).le).le

end Trial
end Lift
end Vision
end BridgeSpectrum
