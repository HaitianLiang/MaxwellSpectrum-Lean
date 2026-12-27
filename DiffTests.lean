import DiffResidual

/-! Construction of the comparison maps from explicit core estimates and a trial family. No abstract comparison or symmetry is an input. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


open scoped RealInnerProductSpace

variable (hn : 3 ≤ n) {T : ℝ} (ht : 0 < T) (r δ b : ℝ)

/-- These analytic estimates have not been proved here. They are stated in
terms of the actual law, the smooth test graph and one recovery orbit.
The first two inequalities quantify only over smooth test graphs. -/
structure Estimates where
  radius : 0 < r
  disjoint : r ≤ 1/4
  small : 0 ≤ δ
  loss : 0 < b
  localize : ∀ v ∈ coreSet hn T, ‖valueMap hn T v‖^2 - ‖scoreMap hn ht r v‖^2 ≤
    δ^2 * ‖valueMap hn T v‖^2 + b * jetCost hn v
  lower : ∀ v ∈ coreSet hn T, completeForm n (conductanceScale hn T) (scoreMap hn ht r v) ≤
    (1+δ) * jetCost hn v
  trial : Fin n → formDomain hn T
  orbit : trialOrbit hn ht trial
  constant : energy (inclusion hn T) (∑ i, trial i) = 0
  close : ‖inclusion hn T (trial (originIndex hn)) - unitWell hn ht r (originIndex hn)‖ ≤ δ/n
  upper : energy (inclusion hn T) (trial (originIndex hn)) ≤
    (1+δ)*conductanceScale hn T*((n:ℝ)-1)

variable {hn ht r δ b}

theorem all_close (E : Estimates hn ht r δ b) (i : Fin n) :
    ‖inclusion hn T (E.trial i) - unitWell hn ht r i‖ ≤ δ/n := by
  let σ := Equiv.swap (originIndex hn) i
  have hσ : σ (originIndex hn) = i := Equiv.swap_apply_left _ _
  have h := E.close
  rw [← (pull hn ht σ).norm_map,map_sub,E.orbit,unitWell_perm,hσ] at h
  exact h

def fromTests (E : Estimates hn ht r δ b) :
    Comparison (inclusion hn T).toLinearMap (energy (inclusion hn T))
      (completeForm n (conductanceScale hn T)) δ b where
  P := (scoreMap hn ht r).toLinearMap.comp (formDomain hn T).subtype
  I := synthesis E.trial
  J := wellEmbedding hn ht E.radius E.disjoint
  incl := inclusion_inj hn T
  d0 := E.small
  b0 := E.loss
  approx := extend_local hn ht E.small E.loss E.radius E.disjoint E.localize
  down := extend_lower hn ht E.lower
  recover := recovery_norm hn ht E.radius E.disjoint (all_close E)
  up := recovery_energy hn ht E.orbit E.constant E.upper

theorem tested_multiplicity (E : Estimates hn ht r δ b)
    (hd : δ ≤ 1/8) (hb : b*(n*conductanceScale hn T) ≤ 1/64) :
    0 < lowValue (inclusion hn T) 1 ∧
    (∀ j : Fin n, 0 < j.val → lowValue (inclusion hn T) j.val = lowValue (inclusion hn T) 1) ∧
    Module.finrank ℝ (weakSpace (inclusion hn T) (lowValue (inclusion hn T) 1)) = n - 1 ∧
    (∀ s x, WeakMode (inclusion hn T) s x → x ≠ 0 → 0 < s → s ≤ 1/(4*b) →
      s = lowValue (inclusion hn T) 1) :=
  concrete_multiplicity hn ht (r := r) (fromTests E)
    (fun x i => coordinates_apply hn ht r (inclusion hn T x) i) hd hb

end Roots
end MaxwellNetwork
