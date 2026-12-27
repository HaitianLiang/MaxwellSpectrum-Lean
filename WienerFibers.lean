import EscapeProfile

/-! No escaping angular line sequence can reduce the limiting conductance. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
namespace Trial
open Pair
open Sew Sew.Regularity
open scoped ENNReal

open Pair.Rotating
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (B : PinnedGaussian μ) (i : Bool)

theorem far_signal (h : Twice B) : farSignal (explicitKernel B h) i := by
  intro p ρ ht hr y v hv hd M
  obtain ⟨σ,κ,φ,hφ,hs,ha,hu,hκ,hw⟩ :=
    extract_coordinates (fun n => (p n).time) ht hr hv
  let c := fun n => rate (v (φ n)/8)
  have hl : ⊤ ≤ liminf (fun n => ENNReal.ofReal
      (c n * signalAt (p (φ n)) i y (v (φ n)))) atTop := by
    refine le_trans ?_ (pass_signal B i (p ∘ φ) y (v ∘ φ) c
      (fun n => (rate_pos _).le) (fun _ => ⊤) ?_)
    · simp
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (half_avoid B 0)] with z hz
    have hm : good (adaptedM i (compactArg |σ| κ (1-|κ|)) (B.path z.2)) :=
      adapted_pos B i (by ring) (by rw [hκ]; exact hs) hw _ hz
    apply ENNReal.tendsto_ofReal_atTop.comp
    exact escape_profile B i (T := fun n => (p (φ n)).T) (v := v ∘ φ)
      (fun n => (p (φ n)).time) (ht.comp hφ.tendsto_atTop) (hr.comp hφ.tendsto_atTop)
      (fun n => hv _) (hd.comp hφ.tendsto_atTop) hs ha hu y z hm
  obtain ⟨n,hn⟩ := (eventually_lt_of_lt_liminf ((ENNReal.ofReal_lt_top (r := M)).trans_le hl)).exists
  exact ⟨φ n,le_of_lt (lt_of_not_ge fun h' => not_lt_of_ge (ENNReal.ofReal_le_ofReal h') hn)⟩

theorem wiener_fibers (A : Wiener μ) : fibersExist (visionKernel A) := by
  refine exists_of_signals fun i => ⟨far_signal (pinned A) i (twice_wiener A),
    profileMass (pinned A) i,near_signal (pinned A) i (twice_wiener A),?_⟩
  exact (frozen_mass (pinned A) i).ge

theorem wiener_cutoff (A : Wiener μ) {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {T r : ι → ℝ} {ρ : ℝ} (ht : Tendsto T l (𝓝[>] 0)) (hr : Tendsto r l (𝓝 ρ)) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ i in l,
      ∀ p : Parameters (visionKernel A), p.T = T i → p.tilt = r i →
        (1-δ)*p.data.gate ≤ cutoffMass p (allowance p δ slack) :=
  cutoff_from_fibers (smooth_explicit _ _) rfl (wiener_fibers A) ht hr

end Trial
end Lift
end Vision
end BridgeSpectrum
