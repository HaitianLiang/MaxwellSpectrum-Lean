import SewNormal

/-! Pin and paste two independent fluctuations with a normal midpoint. Only the marginals are required. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
open Pair.Rotating

namespace Sew
open scoped ENNReal

open ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  (B : PinnedGaussian μ)

def paste (z : ℝ × Ω × Ω) (u : ℝ) :=
  if u ≤ 1/2 then half z.1 (B.path z.2.1) (2*u)
  else half z.1 (B.path z.2.2) (2-2*u)

theorem paste_mid (z : ℝ × Ω × Ω) : paste B z (1/2) = z.1 := by
  simp [paste,half,show (2:ℝ)*(1/2)=1 by norm_num,B.pin1]

theorem paste_right (z : ℝ × Ω × Ω) {u : ℝ} (hu : 1/2 ≤ u) :
    paste B z u = half z.1 (B.path z.2.2) (2-2*u) := by
  rcases hu.eq_or_lt with e|e
  · subst u; rw [paste_mid]; norm_num [half,B.pin1]
  · exact if_neg (not_le.mpr e)

theorem paste_continuous (z : ℝ × Ω × Ω) : Continuous (paste B z) := by
  have h₁ := B.cont z.2.1; have h₂ := B.cont z.2.2
  unfold paste half
  apply Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
  intro u hu
  change u = 1/2 at hu
  subst u
  norm_num [B.pin1]

theorem paste_joint : Measurable (Function.uncurry (paste B)) := by
  have h₁ : Measurable (fun z : (ℝ × Ω × Ω) × ℝ => B.path z.1.2.1 (2*z.2)) :=
    B.joint.comp (show Measurable (fun z : (ℝ × Ω × Ω) × ℝ => (z.1.2.1,2*z.2)) by fun_prop)
  have h₂ : Measurable (fun z : (ℝ × Ω × Ω) × ℝ => B.path z.1.2.2 (2-2*z.2)) :=
    B.joint.comp (show Measurable (fun z : (ℝ × Ω × Ω) × ℝ => (z.1.2.2,2-2*z.2)) by fun_prop)
  unfold Function.uncurry paste half
  exact Measurable.ite (measurableSet_le measurable_snd measurable_const)
    ((by fun_prop : Measurable (fun z : (ℝ × Ω × Ω) × ℝ => 2*z.2*z.1.1)).add
      (measurable_const.mul h₁))
    ((by fun_prop : Measurable (fun z : (ℝ × Ω × Ω) × ℝ => (2-2*z.2)*z.1.1)).add
      (measurable_const.mul h₂))

variable [IsProbabilityMeasure μ]

theorem projected_half (p : Ω × Ω → Ω) (hp : Measurable p) (hμ : (μ.prod μ).map p = μ)
    {r : ℝ} (hr : r ∈ unitTime) {u : ℝ} (hu : u ∈ unitTime) (he : u = r/2 ∨ u = 1-r/2) :
    (space μ).map (fun z => half z.1 (B.path (p z.2)) r) =
      gaussianReal 0 ⟨u*(1-u),mul_nonneg hu.1 (sub_nonneg.mpr hu.2)⟩ := by
  have hm : Measurable (fun y => B.path y r) := B.noise.at_time r
  apply half_normal (P := fun x => B.path (p x)) hr (hm.comp hp) _ u he
  exact (Measure.map_map hm hp).symm.trans (by rw [hμ,B.marginal _ hr])

def joined : PinnedGaussian (space μ) where
  path := paste B
  joint := paste_joint B
  cont := paste_continuous B
  pin0 := by intro z; norm_num [paste,half,B.pin0]
  pin1 := by intro z; norm_num [paste,half,B.pin0]
  marginal := by
    intro u hu
    have h₀ := hu.1; have h₁ := hu.2
    by_cases h : u ≤ 1/2
    · simp only [paste,if_pos h]
      exact projected_half B Prod.fst measurable_fst (by simp)
        (by constructor <;> linarith) hu (Or.inl (by ring))
    · simp only [paste,if_neg h]
      exact projected_half B Prod.snd measurable_snd (by simp)
        (by constructor <;> linarith) hu (Or.inr (by ring))

end Sew

end Lift
end Vision
end BridgeSpectrum

