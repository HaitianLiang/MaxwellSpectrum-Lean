import DiffCoreSet

/-! Two numerical inequalities on the smooth core suffice for localization and lower comparison on the concrete closed energy. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


open scoped RealInnerProductSpace

variable (hn : 3 ≤ n) {T r : ℝ} (ht : 0 < T)

def jetCost (v : Jet hn T) := ∑ u : Dir n, ‖v (some u)‖^2

def scoreMap (r : ℝ) : Jet hn T →L[ℝ] Vertices n :=
  (wellCoordinates hn ht r).comp (valueMap hn T)

theorem residual_identity (hr : 0 < r) (hs : r ≤ 1/4) (v : Jet hn T) :
    ‖valueMap hn T v - wellEmbedding hn ht hr hs (scoreMap hn ht r v)‖^2 =
      ‖valueMap hn T v‖^2 - ‖scoreMap hn ht r v‖^2 := by
  let a := scoreMap hn ht r v
  have h (i : Fin n) : ⟪valueMap hn T v,unitWell hn ht r i⟫ = a i :=
    (coordinates_apply hn ht r (valueMap hn T v) i).symm
  have he : ⟪valueMap hn T v,wellEmbedding hn ht hr hs a⟫ = ‖a‖^2 := by
    change ⟪valueMap hn T v,∑ i, a i • unitWell hn ht r i⟫ = _
    rw [inner_sum,PiLp.norm_sq_eq_of_L2]
    exact sum_congr rfl fun i _ => by rw [real_inner_smul_right,h,Real.norm_eq_abs,sq_abs,sq]
  rw [norm_sub_sq_real,LinearIsometry.norm_map,he]
  unfold a
  ring

theorem cost_continuous (T : ℝ) : Continuous (jetCost hn (T := T)) := by
  unfold jetCost
  refine continuous_finset_sum _ fun i _ => ?_
  exact ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Slot n => Physical hn T) (some i)).continuous.norm).pow 2

theorem extend_test {T : ℝ} {a b : Jet hn T → ℝ} (ha : Continuous a) (hb : Continuous b)
    (h : ∀ v ∈ coreSet hn T, a v ≤ b v) (x : formDomain hn T) : a x.val ≤ b x.val := by
  have hv : x.val ∈ closure (coreSet hn T) := by rw [← jet_closure]; exact x.property.1
  exact closure_minimal (show coreSet hn T ⊆ {v | a v ≤ b v} from fun v hv => h v hv)
    (isClosed_le ha hb) hv

theorem extend_local {δ b : ℝ} (hd : 0 ≤ δ) (hb : 0 < b) (hr : 0 < r) (hs : r ≤ 1/4)
    (hl : ∀ v ∈ coreSet hn T, ‖valueMap hn T v‖^2 - ‖scoreMap hn ht r v‖^2 ≤
      δ^2 * ‖valueMap hn T v‖^2 + b * jetCost hn v) (x : formDomain hn T) :
    ‖inclusion hn T x - wellEmbedding hn ht hr hs (scoreMap hn ht r x.val)‖ ≤
      δ * ‖inclusion hn T x‖ + √(b * energy (inclusion hn T) x) := by
  have h := extend_test hn
    (a := fun v => ‖valueMap hn T v‖^2 - ‖scoreMap hn ht r v‖^2)
    (b := fun v => δ^2 * ‖valueMap hn T v‖^2 + b * jetCost hn v)
    (by fun_prop) (by have := cost_continuous hn T; fun_prop) hl x
  rw [← residual_identity hn ht hr hs] at h
  have hk : jetCost hn x.val = energy (inclusion hn T) x := (energy_formula _ _ _).symm
  rw [hk,show valueMap hn T x.val = inclusion hn T x from rfl] at h
  have hq := energy_positive hn T x
  have he := Real.sq_sqrt (mul_nonneg hb.le hq)
  exact le_of_sq_le_sq (by nlinarith [show 0 ≤ δ * ‖inclusion hn T x‖ *
    √(b * energy (inclusion hn T) x) by positivity]) (by positivity)

theorem extend_lower {δ b : ℝ}
    (hd : ∀ v ∈ coreSet hn T, completeForm n b (scoreMap hn ht r v) ≤
      (1+δ) * jetCost hn v) (x : formDomain hn T) :
    completeForm n b (scoreMap hn ht r x.val) ≤ (1+δ) * energy (inclusion hn T) x := by
  have hc : Continuous (fun z => completeForm n b z) := by
    simp_rw [complete_identity]
    have h : Continuous (total n) := (total n).continuous_of_finiteDimensional
    fun_prop
  rw [energy_formula]
  exact extend_test hn (hc.comp (scoreMap hn ht r).continuous)
    (continuous_const.mul (cost_continuous hn T)) hd x

end Roots
end MaxwellNetwork
