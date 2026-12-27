import PulseVariance

/-! Two-sided bounds uniform in the support radius, with the original energy and the original, unconditioned physical variance. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


def boxRates (hn : 3 ≤ n) (T R : ℝ) : Set ℝ :=
  {s | ∀ f, testClass f → (∀ z, R ≤ ‖z.2‖ → f z = 0) →
    s * physicalVariance hn T f ≤ physicalEnergy hn T f}

def boxGap (hn : 3 ≤ n) (T R : ℝ) := sSup (boxRates hn T R)

theorem box_closed (hn : 3 ≤ n) (T R : ℝ) : IsClosed (boxRates hn T R) := by
  unfold boxRates
  simp_rw [Set.setOf_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le (continuous_id.mul continuous_const) continuous_const

theorem box_zero (hn : 3 ≤ n) (T R : ℝ) : 0 ∈ boxRates hn T R := by
  intro f _ _
  rw [zero_mul]
  exact sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

theorem box_upper (hn : 3 ≤ n) {u : ℝ} (hu : u < 1/4) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, ∀ R : ℝ, 2 ≤ R → ∀ s ∈ boxRates hn T R, s ≤ exp (-u/T) := by
  obtain ⟨ρ,hp,hr,hs⟩ := choose_width hu
  let i := originIndex hn
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  obtain ⟨C,_,hC⟩ := pulse_cut_energy hn (margin_pos hp hr) i
  have h := (pulse_seam_decay hn hp hr hs).mul_const C
  rw [zero_mul] at h
  have h₀ : 0 < 1/(8*(n:ℝ)) := by positivity
  filter_upwards [self_mem_nhdsWithin,pulse_variance hn hp hr (initial_pair hn),
    h.eventually (ge_mem_nhds h₀)] with T ht hv hE
  intro R hR s hS
  let f := truncated ρ i 1
  have hF : ∀ z : Full n, R ≤ ‖z.2‖ → f z = 0 := by
    intro z hz
    simp [f,truncated,pulse_cut_zero (hR.trans hz)]
  have he := (hS f (truncated_smooth ρ i zero_lt_one) hF).trans (hC T ht)
  by_cases hx : 0 ≤ s
  · have hx' := (mul_le_mul_of_nonneg_left hv hx).trans he
    have h₁ := (mul_le_mul_of_nonneg_left hx' (exp_pos (u/T)).le)
    rw [← mul_assoc,← mul_assoc] at h₁
    rw [neg_div,exp_neg,← one_div,le_div_iff₀ (exp_pos _),mul_comm]
    exact le_of_mul_le_mul_right (by rw [one_mul]; exact h₁.trans hE) h₀
  exact (le_of_not_ge hx).trans (exp_pos _).le

theorem box_optimal (hn : 3 ≤ n) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, ∀ R : ℝ, 2 ≤ R →
      IsGreatest (boxRates hn T R) (boxGap hn T R) ∧ physicalGap hn T ≤ boxGap hn T R := by
  filter_upwards [self_mem_nhdsWithin,box_upper hn (by norm_num : (0:ℝ)<1/4)] with T ht h
  intro R hR
  have hB : BddAbove (boxRates hn T R) := ⟨_,h R hR⟩
  have hL : IsGreatest (boxRates hn T R) (boxGap hn T R) :=
    ⟨(box_closed hn T R).csSup_mem ⟨_,box_zero hn T R⟩ hB,fun _ hx => le_csSup hB hx⟩
  exact ⟨hL,hL.2 (fun f hf _ => (physical_poincare hn (show 0 < T from ht)).2.1 f hf)⟩

theorem box_uniform (hn : 3 ≤ n) {u v : ℝ} (hu : u < 1/4) (hv : 1/4 < v) :
    ∀ᶠ T : ℝ in 𝓝[>] 0, ∀ R : ℝ, 2 ≤ R → R ≤ pulseRadius T/2 →
      IsGreatest (boxRates hn T R) (boxGap hn T R) ∧
      exp (-v/T) ≤ boxGap hn T R ∧ boxGap hn T R ≤ exp (-u/T) := by
  filter_upwards [box_upper hn hu,box_optimal hn,pulse_poincare hn hv] with T ha hb hc
  intro R hR hR'
  have H := (hb R hR).1
  exact ⟨H,H.2 (fun f hf hs => hc f hf (fun z hz => hs z (hR'.trans hz))),ha R hR _ H.1⟩

end Roots
end MaxwellNetwork
