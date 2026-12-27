import GateScale

/-! The gate coefficient has a positive scaled limit. A closed plateau test has energy at most a fixed multiple of that coefficient. -/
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

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {ρ : ℝ}

def trialAt {K : Kernel Pose} (hvol : K.vol = (volume : Measure Pose).restrict fundamental)
    (hK : SmoothKernel K) (p : Parameters K) (D : ℝ) : Prop :=
  let F := frame hvol hK p
  ∃ u : F.domain, Plateau p (F.evaluation u) ∧ (∑ j, ‖F.derivative j u‖^2) ≤ D*p.data.gate

/-- The coefficient D is fixed along the family. Sharp optimality of the gate would require
an upper factor tending to 1, and a separate lower bound for every smooth test. -/
theorem wiener_gate_bound [l.NeBot] (A : Wiener μ) {T r : ι → ℝ}
    (ht : Tendsto T l (𝓝[>] 0)) (hr : Tendsto r l (𝓝 ρ)) :
    let B := pinned A
    let K := explicitKernel B (twice_wiener A)
    ∃ p : ι → Parameters K,
    (∀ᶠ i in l, (p i).T = T i ∧ (p i).tilt = r i ∧
      (p i).law = law B (T i) (π/2-T i*r i)) ∧
    let F := fun i => frame rfl (smooth_explicit B (twice_wiener A)) (p i)
    Tendsto (fun i => T i ^ ((3:ℝ)/2) * exp (π^2/(8*T i)) * (p i).data.gate) l
      (𝓝 (gateScale/centerLimit ρ)) ∧
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ᶠ i in l,
      0 ≤ gap (F i).evaluation (F i).derivative ∧
      T i ^ ((3:ℝ)/2) * exp (π^2/(8*T i)) * gap (F i).evaluation (F i).derivative ≤ C ∧
      trialAt rfl (smooth_explicit B (twice_wiener A)) (p i) D := by
  let B := pinned A
  let K := explicitKernel B (twice_wiener A)
  have hvol : K.vol = (volume : Measure Pose).restrict fundamental := rfl
  obtain ⟨p,hp⟩ := parameters hvol ht hr
  have ht' : Tendsto (fun i => (p i).T) l (𝓝[>] 0) := ht.congr' (hp.mono fun _ h => h.1.symm)
  have hr' : Tendsto (fun i => (p i).tilt) l (𝓝 ρ) := hr.congr' (hp.mono fun _ h => h.2.symm)
  obtain ⟨C,hc,hg⟩ := critical_upper B p (pinned_law A) ht' hr'
  obtain ⟨D,hd,htrial⟩ := gate_trial B p (pinned_law A) ht' hr'
  refine ⟨p,?_,?_,C,D,hc,hd,?_⟩
  · filter_upwards [hp] with i hi
    refine ⟨hi.1,hi.2,?_⟩
    rw [frame_law A (twice_wiener A),Parameters.angle,hi.1,hi.2]
  · refine (gate_limit B p (pinned_law A) ht' hr').congr' ?_
    filter_upwards [hp] with i hi
    rw [← hi.1]
    rfl
  · filter_upwards [hp,hg,htrial] with i hi hg' htri
    rw [← hi.1]
    exact ⟨hg'.1,hg'.2,htri⟩

end Trial
end Lift
end Vision
end BridgeSpectrum
