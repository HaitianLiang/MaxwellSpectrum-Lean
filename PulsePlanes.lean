import PulseDomain

/-! A lower bound on all trial planes without escaping vectors, and an escape certificate for any competing plane in the original min–max problem. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


def pulseBounds (hn : 3 ≤ n) (T : ℝ) (k : ℕ) : Set ℝ :=
  {r | 0 ≤ r ∧ ∃ U : Coeff k →ₗ[ℝ] formDomain hn T, Function.Injective U ∧
    (∀ x, energy (inclusion hn T) (U x) ≤ r * ‖inclusion hn T (U x)‖^2) ∧
    ∀ x, x ≠ 0 → pulseTight hn T (U x)}

def pulseLevel (hn : 3 ≤ n) (T : ℝ) (j : ℕ) := sInf (pulseBounds hn T (j+1))

theorem pulse_sub (hn : 3 ≤ n) (T : ℝ) (k : ℕ) :
    pulseBounds hn T k ⊆ bounds (inclusion hn T).toLinearMap (energy (inclusion hn T)) k := by
  rintro r ⟨hr,U,hi,he,_⟩
  exact ⟨hr,U,hi,he⟩

theorem pulse_witness {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]
    {k : ℕ} (A : Coeff k →ₗ[ℝ] Y) (hk : Module.finrank ℝ Y < k) :
    ∃ x, A x = 0 ∧ x ≠ 0 := by
  have h : ¬Function.Injective A := by
    intro hi
    have hd := LinearMap.finrank_le_finrank_of_injective hi
    simp only [Coeff,Module.finrank_fin_fun] at hd
    exact (not_le_of_gt hk) hd
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot'] at h
  push_neg at h
  exact h

theorem pulse_necessary (hn : 3 ≤ n) {r u : ℝ} (hr : 0 < r) (hs : r ≤ 1/4) (hu : 1/4 < u) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, ∀ (ht : 0 < T) {k : ℕ}, 1 < k →
      ∀ (U : Coeff k →ₗ[ℝ] formDomain hn T), Function.Injective U →
        ∃ x, x ≠ 0 ∧ total n (scoreMap hn ht r (U x).val) = 0 ∧
          (exp (-u/T)*‖inclusion hn T (U x)‖^2 ≤ energy (inclusion hn T) (U x) ∨
            exp (-(1/8)/T)*‖inclusion hn T (U x)‖^2 ≤ ‖pulseMap hn T (inclusion hn T (U x))‖^2) := by
  filter_upwards [pulse_centered hn hr hs hu] with T h
  intro ht k hk U _
  let A := (total n).comp (((scoreMap hn ht r).toLinearMap.comp (formDomain hn T).subtype).comp U)
  obtain ⟨x,hx,hx'⟩ := pulse_witness A (by simpa using hk)
  refine ⟨x,hx',hx,?_⟩
  by_cases hq : pulseTight hn T (U x)
  · exact Or.inl (h ht _ hx hq)
  exact Or.inr (not_lt.mp hq)

theorem pulse_pos (hn : 3 ≤ n) {T : ℝ} {k : ℕ} {U : Coeff k →ₗ[ℝ] formDomain hn T}
    (hi : Function.Injective U) {x : Coeff k} (hx : x ≠ 0) : 0 < ‖inclusion hn T (U x)‖^2 := by
  apply pow_pos
  apply norm_pos_iff.mpr
  intro h
  exact hx (hi (inclusion_inj hn T (by simpa using h)))

theorem pulse_lower (hn : 3 ≤ n) {u : ℝ} (hu : 1/4 < u) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, ∀ {k : ℕ}, 1 < k → ∀ r ∈ pulseBounds hn T k, exp (-u/T) ≤ r := by
  filter_upwards [self_mem_nhdsWithin,pulse_necessary hn (by norm_num : (0:ℝ)<1/4) le_rfl hu]
    with T ht h
  rintro k hk r ⟨_,U,hi,he,hq⟩
  obtain ⟨x,hx,_,ha⟩ := h ht hk U hi
  exact le_of_mul_le_mul_right ((ha.resolve_right (not_le.mpr (hq x hx))).trans (he x))
    (pulse_pos hn hi hx)

theorem pulse_above_cluster (hn : 3 ≤ n) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ T : ℝ in 𝓝[>] 0, ∀ {k : ℕ}, n < k →
      ∀ r ∈ pulseBounds hn T k, exp (-(1/4-δ)/T) ≤ r := by
  obtain ⟨δ,hd,h⟩ := pulse_fast hn (by norm_num : (0:ℝ)<1/4) le_rfl
  refine ⟨δ,hd,?_⟩
  filter_upwards [self_mem_nhdsWithin,h] with T ht hT
  have ht' : 0 < T := ht
  rintro k hk r ⟨_,U,hi,he,hq⟩
  let A := ((scoreMap hn ht' (1/4)).toLinearMap.comp (formDomain hn T).subtype).comp U
  obtain ⟨x,hx,hx'⟩ := pulse_witness A (by simpa [Vertices] using hk)
  exact le_of_mul_le_mul_right ((hT ht' (U x) hx (hq x hx')).trans (he x)) (pulse_pos hn hi hx')

end Roots
end MaxwellNetwork
