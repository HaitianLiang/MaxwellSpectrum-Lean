import PulseTurn

/-! Adjugate stability stated directly in terms of the Gaussian action. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


theorem pulse_sample_bound {R : ℝ} {q : Point} (hq : ‖q‖ ≤ R) (x : ℝ) :
    |-q.2 * cos x + q.1 * sin x| ≤ R+R := by
  simp only [Prod.norm_def,Real.norm_eq_abs,max_le_iff] at hq
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_neg,abs_mul]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans hq.2)
    ((mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans hq.1)

theorem pulse_sample {R u : ℝ} (hr : 1 ≤ R) (hu : 0 ≤ u) {q p : Point}
    (hq : ‖q‖ ≤ R) (hp : ‖p‖ ≤ R) (hd : ‖q-p‖ ≤ u) {φ ψ : ℝ → ℝ}
    {s : ℝ} (hs : |φ s-ψ s| ≤ u) :
    |sample φ (-q.2) q.1 s - sample ψ (-p.2) p.1 s| ≤ 16*R^2*u := by
  have hv := add_le_add (pulse_sample_bound hq (φ s)) (pulse_sample_bound hp (ψ s))
  simp only [Prod.norm_def,Real.norm_eq_abs,max_le_iff,Prod.fst_sub,Prod.snd_sub] at hq hd
  have h₁ := pulse_component (x := -q.2) (y := -p.2) hu (by simpa using hq.2)
    (abs_cos_le_one _) (by rw [show -q.2 - -p.2 = -(q.2-p.2) by ring,abs_neg]; exact hd.2) ((pulse_cos _ _).trans hs)
  have h₂ := pulse_component hu hq.1 (abs_sin_le_one _) hd.1 ((pulse_sin _ _).trans hs)
  refine (pulse_sq (X := 4*R*u) ?_ hv).trans (le_of_eq (by ring))
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans (by nlinarith))

theorem pulse_adjugate {R u t : ℝ} (ht : 0 < t) (hr : 1 ≤ R) (hu : 0 ≤ u) {q p : Point}
    (hq : ‖q‖ ≤ R) (hp : ‖p‖ ≤ R) (hd : ‖q-p‖ ≤ u) {φ ψ : ℝ → ℝ}
    (hf : Continuous φ) (hg : Continuous ψ) (h : ∀ s ∈ unitTime, |φ s-ψ s| ≤ u)
    (hm : good (covariance φ)) (hn' : good (covariance ψ)) :
    pulseAction t (covariance φ) q * (2*t) * (covariance φ).det -
    pulseAction t (covariance ψ) p * (2*t) * (covariance ψ).det ≤ 16*R^2*u := by
  have he {M : Sym} (hM : good M) (z : Point) :
      pulseAction t M z * (2*t) * M.det = quadratic M (-z.2) z.1 := by
    have hh := hM.2.2
    unfold pulseAction quadratic dual
    dsimp
    field_simp; ring
  have hi (f : ℝ → ℝ) (hc : Continuous f) (x y : ℝ) :
      IntegrableOn (sample f x y) unitTime :=
    (show Continuous (sample f x y) by unfold sample; fun_prop).integrableOn_Icc
  rw [he hm,he hn',integrate_quad hf,integrate_quad hg,← integral_sub (hi _ hf _ _) (hi _ hg _ _)]
  refine (setIntegral_mono_on ((hi _ hf _ _).sub (hi _ hg _ _))
    (integrableOn_const.mpr (Or.inr (by simp [unitTime]))) measurableSet_Icc
    (g := fun _ => 16*R^2*u) (fun s hs => le_trans (le_abs_self _)
      (pulse_sample hr hu hq hp hd (h s hs)))).trans ?_
  simp [unitTime,Real.volume_real_Icc]

end Roots
end MaxwellNetwork
