import PulseChain

/-! Radial difference at the prescribed contraction, localized only at the start. The number of segments is explicit. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


def pulseRadial (hn : 3 ≤ n) (T r : ℝ) (f : Full n → ℝ) :=
  driftInside hn T r (pulseDiff f 1 (driftScale T))

theorem pulse_radial (hn : 3 ≤ n) {T R K u : ℝ} (ht : 0 < T) (H : PulseWindow n (T/2) R K u)
    (hv : speed n (T/2) ≤ 1) (hu : u ≤ 1/2) (hs : T/2 ≤ 1/2)
    {b : Coord n} {c : ℝ} (hc : driftControl b c) (hb : ‖b‖ ≤ u/16) (hturn : lengthSq b ≤ T/2)
    {N : ℕ} (hN : 0 < N) (hl : R/2 ≤ N*(c*u)) {f : Full n → ℝ} (hf : testClass f) :
    driftVolume n T * pulseRadial hn T (R/2) f ≤
      (N:ℝ≥0∞)^2 * (pulseUnit n * (pulseToll (T/2) * ENNReal.ofReal (physicalEnergy hn T f))) := by
  let a := fun i : ℕ => 1-(i:ℝ)/N*(1-driftScale T)
  have hp : 0 < (N:ℝ) := by exact_mod_cast hN
  obtain ⟨h₁,h₂⟩ := driftScale_bounds ht hs
  have he (i : ℕ) (hi : i ≤ N) : driftScale T ≤ a i ∧ a i ≤ 1 := by
    have hx : (i:ℝ)/N ≤ 1 := (div_le_one hp).mpr (by exact_mod_cast hi)
    have hy : 0 ≤ (i:ℝ)/N := by positivity
    unfold a
    constructor <;> nlinarith
  have ha : a 0 = 1 := by simp [a]
  have hb' : a N = driftScale T := by simp [a,hp.ne']
  have h (i : ℕ) (hi : i ∈ Finset.range N) :
      driftVolume n T * driftInside hn T (R/2) (pulseDiff f (a i) (a (i+1))) ≤
        pulseUnit n * (pulseToll (T/2) * ENNReal.ofReal (physicalEnergy hn T f)) := by
    have hi' := mem_range.mp hi
    refine pulse_one hn ht H hv hu hf hc hb hturn (he i hi'.le).1 (he i hi'.le).2
      (he _ hi').1 (he _ hi').2 ?_
    rw [show a i-a (i+1)=(1-driftScale T)/(N:ℝ) by unfold a; push_cast; ring,
      abs_of_nonneg (div_nonneg (by linarith) hp.le),div_mul_eq_mul_div,div_le_iff₀ hp]
    nlinarith [H.radius]
  have hh := pulse_telescope hn hf a N h
  rw [ha,hb'] at hh
  exact hh

end Roots
end MaxwellNetwork
