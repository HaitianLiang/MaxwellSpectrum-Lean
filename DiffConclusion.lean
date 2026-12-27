import DiffSecond
import RootInterlace

/-! Removal of the free positive coefficient from the finite graph. These limits are graph limits, with no continuum comparison used. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


def secondIndex (hn : 3 ≤ n) : Fin n := ⟨1,by omega⟩

theorem initial_pair (hn : 3 ≤ n) : originIndex hn ≠ secondIndex hn := by
  intro h
  have := congrArg Fin.val h
  simp [originIndex,secondIndex] at this

def geometricAlpha (hn : 3 ≤ n) := prefactorN (originIndex hn) (secondIndex hn)

theorem geometricAlpha_pos (hn : 3 ≤ n) : 0 < geometricAlpha hn :=
  prefactor_pos hn (initial_pair hn)

theorem sum_two_contacts (hn : 3 ≤ n) {i j : Fin n} (hij : i ≠ j) :
    geometricAlpha hn = √(2/π) * (weightK i j + otherK i j) / weightW i := by
  rw [geometricAlpha,(independent_pair (initial_pair hn) hij).2.2,prefactorN,two_gate_equal]
  ring

def geometricGraph (hn : 3 ≤ n) (t : ℝ) (d : Coord n) := scaled (geometricAlpha_pos hn) t d

theorem geometric_barrier (hn : 3 ≤ n) {d : ℝ → Coord n} {k : ℝ → ℕ}
    (hd : Tendsto d (𝓝[>] 0) (𝓝 0))
    (hk : ∀ᶠ t : ℝ in 𝓝[>] 0, 2 ≤ k t ∧ k t ≤ n) :
    Tendsto (fun t => t*log ((geometricGraph hn t (d t)).gamma (k t)))
      (𝓝[>] 0) (𝓝 (-(1:ℝ)/4)) :=
  moving_barrier (geometricAlpha_pos hn) (by omega) hd hk

theorem geometric_critical (hn : 3 ≤ n) {d : ℝ → Coord n} {τ : Coord n} {k : ℕ}
    (hk : k ≤ n) (hd : Tendsto (fun t : ℝ => t⁻¹ • d t) (𝓝[>] 0) (𝓝 τ)) :
    Tendsto (fun t => (geometricGraph hn t (d t)).gamma k / scale (geometricAlpha hn) t)
      (𝓝[>] 0) (𝓝 (level LinearMap.id (critical τ) k)) := by
  refine (critical_graph hk hd).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have h : 0 < t := ht
  have hp := scale_pos (geometricAlpha_pos hn) h
  have hx (x : Vertices n) : (geometricGraph hn t (d t)).q x =
      scale (geometricAlpha hn) t * (network one_pos t (d t)).q x := by
    rw [geometricGraph,scaled,dif_pos h,network_matrix,network_matrix,one_mul]
  rw [scale_graph hp hx hk,mul_div_cancel_left₀ _ hp.ne']

end Roots
end MaxwellNetwork
