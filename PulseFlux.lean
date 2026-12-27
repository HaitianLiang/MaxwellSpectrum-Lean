import PulseFisher

/-! The actual periodized density, its horizontal score, and the two integration estimates needed by this route. The passage from those estimates to the spectrum is formalized here. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


def pulseDensity (hn : 3 ≤ n) (t : ℝ) (z : Cover n) :=
  (wrapped t z.1 * density hn t 0 z * density hn t z (ray (originIndex hn),0)).toReal

def pulseScore (hn : 3 ≤ n) (T : ℝ) (x : State n) (u : Dir n) :=
  deriv (fun s => log (pulseDensity hn (T/2) (runField (liftState hn x.val) s u))) 0

def pulseFisher (hn : 3 ≤ n) (T : ℝ) (f : Full n → ℝ) :=
  ∫ x, pulseFraction x.val.2 * (f x.val)^2 * (∑ u, (pulseScore hn T x u)^2)
    ∂maxwellMeasure hn T

theorem pulseFisher_nn (hn : 3 ≤ n) (T : ℝ) (f : Full n → ℝ) : 0 ≤ pulseFisher hn T f :=
  integral_nonneg fun _ => mul_nonneg (mul_nonneg (pulseFraction_range hn _).1.le (sq_nonneg _))
    (sum_nonneg fun _ _ => sq_nonneg _)

def PulseIntegration (hn : 3 ≤ n) (T C : ℝ) :=
  ∀ f, testClass f → pulseExteriorTest f →
    let M := secondMoment hn T f
    let E := physicalEnergy hn T f
    let I := pulseFisher hn T f
    (I ≤ C/(T/2)^5*M + √I * √(8*(E+M))) ∧
    (M^2 ≤ C*(T/2)^2*E*(M+I))

theorem pulse_fisher_dirichlet (hn : 3 ≤ n) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ᶠ T : ℝ in 𝓝[>] 0, PulseIntegration hn T C) {v : ℝ} (hv : 0 < v) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, ExteriorDirichlet hn T v := by
  refine pulse_polynomial_exit hn (K := pulseExitCost C) ?_ hv
  filter_upwards [short_time_speed (n := n) zero_lt_one,h] with T ht hT
  intro f hf hz
  obtain ⟨hI,hD⟩ := hT f hf hz
  exact pulse_exit_absorb (half_pos ht.1) ht.2.1 hc (pulseFisher_nn hn T f)
    (integral_nonneg fun _ => sq_nonneg _)
    (sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _) hI hD

theorem pulse_fisher_to_spectrum (hn : 3 ≤ n)
    (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in 𝓝[>] 0, PulseIntegration hn T C) :
    (∀ᶠ T : ℝ in 𝓝[>] 0, 0 < physicalGap hn T ∧
      (∀ j : Fin n, 0 < j.val → lowValue (inclusion hn T) j.val = physicalGap hn T) ∧
      Module.finrank ℝ (weakSpace (inclusion hn T) (physicalGap hn T)) = n - 1) ∧
    Tendsto (fun T => T * log (physicalGap hn T)) (𝓝[>] 0) (𝓝 (-(1/4))) ∧
    ∀ j : ℝ → ℕ, (∀ᶠ T : ℝ in 𝓝[>] 0, 0 < j T ∧ j T < n) →
      Tendsto (fun T => T * log (lowValue (inclusion hn T) (j T))) (𝓝[>] 0) (𝓝 (-(1/4))) := by
  obtain ⟨C,hc,hT⟩ := h
  exact dirichlet_to_spectrum hn
    ⟨1/8,by norm_num,pulse_fisher_dirichlet hn hc hT (by norm_num)⟩

end Roots
end MaxwellNetwork
