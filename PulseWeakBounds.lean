import PulseWeak

/-! Uniform bounds on the best weak Poincaré rate down to a doubly exponential error. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


def pulseMax (n : ℕ) := 1/(16*(n:ℝ))

theorem pulseMax_pos (hn : 3 ≤ n) : 0 < pulseMax n := by
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  unfold pulseMax; positivity

theorem weak_upper (hn : 3 ≤ n) {u : ℝ} (hu : u < 1/4) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, ∀ a : ℝ, a ≤ pulseMax n → ∀ s ∈ weakRates hn T a, s ≤ exp (-u/T) := by
  obtain ⟨ρ,hp,hr,hs⟩ := choose_width hu
  let i := originIndex hn
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  obtain ⟨C,_,hC⟩ := pulse_cut_energy hn (margin_pos hp hr) i
  have h := (pulse_seam_decay hn hp hr hs).mul_const C
  rw [zero_mul] at h
  have h₀ := pulseMax_pos hn
  filter_upwards [self_mem_nhdsWithin,pulse_variance hn hp hr (initial_pair hn),
    h.eventually (ge_mem_nhds h₀)] with T ht hv hE
  intro a ha s hS
  let f := truncated ρ i 1
  have he := (hS f (truncated_smooth ρ i zero_lt_one) 1 (pulse_trial_osc ρ i)).trans (hC T ht)
  have hv' : pulseMax n ≤ physicalVariance hn T f - a * 1^2 := by
    have hh : 1/(8*(n:ℝ)) = 2 * pulseMax n := by unfold pulseMax; field_simp; ring
    rw [hh] at hv
    change 2*pulseMax n ≤ physicalVariance hn T f at hv
    linarith
  by_cases hx : 0 ≤ s
  · have hx' := (mul_le_mul_of_nonneg_left hv' hx).trans he
    have h₁ := (mul_le_mul_of_nonneg_left hx' (exp_pos (u/T)).le)
    rw [← mul_assoc,← mul_assoc] at h₁
    rw [neg_div,exp_neg,← one_div,le_div_iff₀ (exp_pos _),mul_comm]
    exact le_of_mul_le_mul_right (by rw [one_mul]; exact h₁.trans hE) h₀
  exact (le_of_not_ge hx).trans (exp_pos _).le

theorem weak_zero (hn : 3 ≤ n) (T a : ℝ) : 0 ∈ weakRates hn T a := by
  intro f _ _ _
  rw [zero_mul]
  exact sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

theorem weak_optimal (hn : 3 ≤ n) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, ∀ a : ℝ, 0 ≤ a → a ≤ pulseMax n →
      IsGreatest (weakRates hn T a) (weakGap hn T a) ∧ physicalGap hn T ≤ weakGap hn T a := by
  filter_upwards [self_mem_nhdsWithin,weak_upper hn (by norm_num : (0:ℝ)<1/4)] with T ht h
  intro a ha hA
  have hB : BddAbove (weakRates hn T a) := ⟨_,h a hA⟩
  have hL : IsGreatest (weakRates hn T a) (weakGap hn T a) :=
    ⟨(weak_closed hn T a).csSup_mem ⟨_,weak_zero hn T a⟩ hB,fun _ hx => le_csSup hB hx⟩
  refine ⟨hL,hL.2 ?_⟩
  intro f hf B _
  have hp := physical_poincare hn (show 0 < T from ht)
  exact (mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hp.1).trans (hp.2.1 f hf)

theorem weak_uniform (hn : 3 ≤ n) {u v : ℝ} (hu : u < 1/4) (hv : 1/4 < v) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, ∀ a : ℝ, pulseError T ≤ a → a ≤ pulseMax n →
      IsGreatest (weakRates hn T a) (weakGap hn T a) ∧
      exp (-v/T) ≤ weakGap hn T a ∧ weakGap hn T a ≤ exp (-u/T) := by
  filter_upwards [weak_upper hn hu,weak_optimal hn,weak_lower hn hv] with T ha hb hc
  intro a hA hs
  have h := (hb a ((exp_pos _).le.trans hA) hs).1
  refine ⟨h,h.2 ?_,ha a hs _ h.1⟩
  intro f hf B hB
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left
    (mul_le_mul_of_nonneg_right hA (sq_nonneg B)) _) (exp_pos _).le).trans (hc f hf B hB)

end Roots
end MaxwellNetwork
