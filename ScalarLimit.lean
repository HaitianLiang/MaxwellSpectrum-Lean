import FixedBands

/-! Reduction to the compact two-anchor estimate and one explicit integral bound for fixed tolerances. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
open Pair.Rotating

namespace Sew
open scoped ENNReal

open Pair Radial
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Wiener μ) {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]


theorem gap_from_scalar [l.NeBot]
    {T r : ι → ℝ} {ρ s : ℝ}
    (hs : 0 < s) (hs' : s < π^2/8)
    (ht : Tendsto T l (𝓝[>] 0)) (hr : Tendsto r l (𝓝 ρ))
    (G : ∀ᶠ i in l, ∀ p : Parameters (explicitKernel (pinned A) (Regularity.twice_wiener A)), p.T = T i → p.tilt = r i →
      Nonempty (ChainData rfl (smooth_explicit (pinned A) (Regularity.twice_wiener A)) p s))
    (M : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in l,
      ∀ p : Parameters (explicitKernel (pinned A) (Regularity.twice_wiener A)), p.T = T i → p.tilt = r i →
        (1-δ)*p.data.gate ≤ Trial.cutoffMass p (Trial.allowance p δ s)) :
    let B := pinned A
    let d := fun i => π/2-T i*r i
    EndpointModel A ∧
    Tendsto (fun i => massScale (T i) (d i) * (transition B (T i) origin (target (d i))).toReal)
      l (𝓝 ((1+exp (-π*ρ))*Pair.prW)) ∧
    Tendsto (fun i => (law B (T i) (d i)).real (sectorPlus (d i)))
      l (𝓝 (1/(1+exp (-π*ρ)))) ∧
    Tendsto (fun i => (law B (T i) (d i)).real (sectorPlus (d i))ᶜ)
      l (𝓝 (exp (-π*ρ)/(1+exp (-π*ρ)))) ∧
    ∃ p : ι → Parameters (explicitKernel B (Regularity.twice_wiener A)),
    (∀ᶠ i in l, (p i).T = T i ∧ (p i).tilt = r i ∧ (p i).law = law B (T i) (d i)) ∧
    let F := fun i => frame rfl (smooth_explicit B (Regularity.twice_wiener A)) (p i)
    let gapT := fun i => gap (F i).evaluation (F i).derivative
    Tendsto (fun i => T i ^ ((3:ℝ)/2) * exp (π^2/(8*T i)) * gapT i)
      l (𝓝 (16*√(2*(π^2-4)/(π*(3*π^2-4))) * Real.cosh (π*ρ/2))) ∧
    ∀ᶠ i in l, 0 < gapT i ∧
      IsLeast (quotients (F i).evaluation (F i).derivative) (gapT i) ∧
      (∀ f, gapT i * integratedVariance ((F i).evaluation f) ≤ horizontal (F i).derivative f) ∧
      gapT i = lowValue (F i).evaluation 1 := by
  let K := explicitKernel (pinned A) (Regularity.twice_wiener A)
  have hK : SmoothKernel K := smooth_explicit _ _
  let F := fun i (δ : ℝ) => 0 < δ ∧ ∀ p : Parameters K, p.T = T i → p.tilt = r i →
    (1-δ)*p.data.gate ≤ Trial.cutoffMass p (Trial.allowance p δ s)
  have hh : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in l, F i δ :=
    fun δ hδ => (M δ hδ).mono fun _ hi => ⟨hδ,hi⟩
  have hm : ∀ i, ∀ e f, F i e → e ≤ f → F i f := by
    intro i e f he hef
    refine ⟨he.1.trans_le hef,?_⟩
    intro p hp hq
    refine le_trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hef 1) p.data.gate_pos.le)
      ((he.2 p hp hq).trans (Trial.cutoff_mono p hK rfl ?_ ?_))
    · unfold Trial.allowance; positivity
    · exact div_le_div_of_nonneg_right (pow_le_pow_left₀ he.1.le hef 2) (by positivity)
  obtain ⟨ε,he,hf⟩ := Trial.diagonal_error F hh hm ht
  have he' : Tendsto ε l (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨he,hf.mono fun _ h => h.1⟩
  apply gap_from_capacity A hs hs' ht hr he'
  filter_upwards [G,hf,close_angle (angle_limit ht hr)] with i hi hu hd
  intro p hp hq
  refine ⟨hi p hp hq,Trial.capacity_of_cutoff p hK rfl ?_ (hu.2.2 p hp hq)⟩
  rw [Parameters.angle,hp,hq]
  exact hd.trans (by norm_num)

end Sew
end Lift
end Vision
end BridgeSpectrum
