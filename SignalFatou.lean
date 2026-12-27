import FixedSpeed

/-! Fatou's lemma before integrating over the rescaled spatial plane. -/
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

open Pair.Rotating
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (B : PinnedGaussian μ) (i : Bool)

theorem pass_signal {h : Twice B} (p : ℕ → Parameters (explicitKernel B h))
    (y : Point) (v c : ℕ → ℝ) (hc : ∀ n, 0 ≤ c n) (F : Ω × Ω → ℝ≥0∞)
    (hh : ∀ᵐ z ∂μ.prod μ, Tendsto (fun n => ENNReal.ofReal
      (c n*ensemble B i (p n).T (p n).tilt (v n) y z)) atTop (𝓝 (F z))) :
    (∫⁻ z, F z ∂μ.prod μ) ≤ liminf (fun n => ENNReal.ofReal
      (c n * signalAt (p n) i y (v n))) atTop := by
  have ha := lintegral_liminf_le (μ := μ.prod μ)
    (fun n => ensemble_meas B i (p n).time (p n).tilt (v n) y (hc n))
  refine le_trans (lintegral_mono_ae ?_) (ha.trans (liminf_le_liminf
    (Eventually.of_forall fun n => ensemble_lower B i (p n) y (v n) (hc n))))
  filter_upwards [hh] with z hz
  exact hz.liminf_eq.ge

def profileMass (y : Point) := ∫⁻ z, ENNReal.ofReal (frozen B i y z) ∂μ.prod μ

theorem near_signal (h : Twice B) :
    nearSignal (explicitKernel B h) i (profileMass B i) := by
  intro p ρ ht hr y v b hv
  refine pass_signal B i p y v (fun n => rate (v n)) (fun n => (rate_pos _).le)
    (fun z => ENNReal.ofReal (frozen B i y z)) ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (half_avoid B 0)] with z hz
  exact ENNReal.tendsto_ofReal
    (fixed_speed B i (fun n => (p n).time) ht hr hv y z hz)

end Trial
end Lift
end Vision
end BridgeSpectrum
