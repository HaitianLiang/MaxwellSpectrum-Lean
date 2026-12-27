import DriftRadial

/-! Global bound on the exact physical projection residual by energy, a small mass term and the single scalar spatial contraction. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


def driftExponent (n : ℕ) := 3*n+2*spatialDim n

theorem drift_small_radial (hn : 3 ≤ n) {T c : ℝ} (ht : 0 < T) (hu : T/2 ≤ 1/2)
    (hv : speed n (T/2) ≤ 1) {b : Coord n} (hc : driftControl b c) (hct : T/2 ≤ c)
    {f : Full n → ℝ} (hf : testClass f) :
    ENNReal.ofReal (T/2)^driftExponent n * driftSmall hn T (c*(T/2)) f ≤
      2 * windVolume n * driftRadial hn T f +
      2 * (driftCoreConst n * (driftToll (T/2) * ENNReal.ofReal (physicalEnergy hn T f)) +
        driftDiscount T * (windReverseConst n * ENNReal.ofReal (secondMoment hn T f))) := by
  have ha : T/2 ≤ 1 := by linarith
  have hl : driftScale T ≤ c*(T/2) := by
    rw [driftScale,sq]
    exact mul_le_mul_of_nonneg_right hct (half_pos ht).le
  have hs : c*(T/2) ≤ T/2 := mul_le_of_le_one_left (half_pos ht).le (by linarith [hc.2.1])
  have hh : ENNReal.ofReal (T/2)^(3*n) ≤ 1 := pow_le_one' (ENNReal.ofReal_le_one.mpr ha) _
  rw [driftExponent,pow_add,mul_assoc]
  refine (mul_le_mul_left' (drift_radial_step hn ht hu hv hl hs hf) _).trans ?_
  rw [mul_add,mul_left_comm (ENNReal.ofReal _ ^ _) 2,mul_add (ENNReal.ofReal _ ^ _)]
  exact add_le_add (mul_le_of_le_one_left' hh) (mul_le_mul_left'
    (add_le_add (drift_core hn ht ha hv hc hf) (mul_le_of_le_one_left' hh)) _)

def driftDegree (n : ℕ) := driftExponent n + (n+2*spatialDim n)

def driftRhs (hn : 3 ≤ n) (T r : ℝ) (f : Full n → ℝ) :=
  2 * (2 * windVolume n * driftRadial hn T f +
      2 * (driftCoreConst n * (driftToll (T/2) * ENNReal.ofReal (physicalEnergy hn T f)) +
        driftDiscount T * (windReverseConst n * ENNReal.ofReal (secondMoment hn T f)))) +
        (windE n * ENNReal.ofReal (physicalEnergy hn T f) +
        windM n * windLeak T r * ENNReal.ofReal (secondMoment hn T f))

theorem radial_reduction (hn : 3 ≤ n) {r : ℝ} (hr : 0 < r) (hs : r ≤ 1/4) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, ∀ f, testClass f →
      windVolume n * ENNReal.ofReal (T/2)^driftDegree n * windResidual hn T r f ≤
      driftRhs hn T r f := by
  obtain ⟨b,c,hc⟩ := drift_exists hn
  filter_upwards [short_time_speed (n := n) hc.1] with T hT
  obtain ⟨ht,hct,hv⟩ := hT
  have hu : T/2 ≤ 1/2 := by linarith [hc.2.1]
  have ha : T/2 ≤ 1 := by linarith
  have hl : (T/2)^2 ≤ c*(T/2) := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right hct (half_pos ht).le
  have h' : c*(T/2) ≤ T/2 := mul_le_of_le_one_left (half_pos ht).le (by linarith [hc.2.1])
  intro f hf
  let P := ENNReal.ofReal (T/2)^driftExponent n
  have hP : P ≤ 1 := pow_le_one' (ENNReal.ofReal_le_one.mpr ha) _
  have h := mul_le_mul_left' (drift_smaller hn ht ha hv hr hs hl h' hf) P
  rw [mul_add P,mul_left_comm P 2] at h
  refine le_trans (le_of_eq ?_) (h.trans (add_le_add
    (mul_le_mul_left' (drift_small_radial hn ht hu hv hc hct hf) _)
    (mul_le_of_le_one_left' hP)))
  rw [driftDegree,pow_add]
  unfold P
  simp only [mul_assoc]
  rw [mul_left_comm]

end Roots
end MaxwellNetwork
