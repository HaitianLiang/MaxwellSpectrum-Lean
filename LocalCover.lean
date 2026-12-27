import LocalCompare

/-! A time-independent finite cover with arbitrarily small loss in the density, radial contraction and exterior control. -/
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

open Radial Metric

theorem patch_ratio {K : Kernel Pose} (p : Parameters K) {x y : Pose} {ε : ℝ}
    (h : action p y - action p x ≤ ε) :
    p.density y ≤ exp (ε/p.T) * p.density x := by
  have hp := p.density_pos x
  have hq := p.density_pos y
  rw [← div_le_iff₀ hp,← Real.log_le_iff_le_exp (div_pos hq hp),
    Real.log_div hq.ne' hp.ne',le_div_iff₀ p.time]
  unfold action at h
  linarith

def patches (H ε : ℝ) (x : Pose) := interior {y |
  ∀ {K : Kernel Pose} (p : Parameters K), Scores p H → |action p y - action p x| < ε/2}

theorem patch_open (H ε : ℝ) (x : Pose) : IsOpen (patches H ε x) := isOpen_interior

theorem patch_self {H ε : ℝ} (hH : 0 ≤ H) (he : 0 < ε) (x : Pose) :
    x ∈ patches H ε x :=
  mem_interior_iff_mem_nhds.mpr (uniform_compare H hH x (half_pos he))

theorem patch_compare {H ε : ℝ} {x y z : Pose}
    (hy : y ∈ patches H ε x) (hz : z ∈ patches H ε x)
    {K : Kernel Pose} (p : Parameters K) (hs : Scores p H) :
    p.density y ≤ exp (ε/p.T)*p.density z := by
  apply patch_ratio
  have h₁ : |action p y - action p x| < ε/2 := (interior_subset hy) p hs
  have h₂ : |action p z - action p x| < ε/2 := (interior_subset hz) p hs
  linarith only [(abs_lt.mp h₁).2,(abs_lt.mp h₂).1]

theorem cover_compact {H ε : ℝ} (hH : 0 ≤ H) (he : 0 < ε) {S : Set Pose} (hS : IsCompact S) :
    ∃ I : Finset Pose, S ⊆ ⋃ x ∈ I, patches H ε x :=
  hS.elim_finite_subcover (patches H ε) (patch_open H ε)
    (fun x _ => mem_iUnion.mpr ⟨x,patch_self hH he x⟩)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  (A : Wiener μ)

theorem wiener_legs : LegBounds (explicitKernel (pinned A) (twice_wiener A)) Hscore :=
  explicit_bounds _ (twice_wiener A) (wiener_score A)

theorem wiener_cover {ε : ℝ} (he : 0 < ε) {S : Set Pose} (hS : IsCompact S) :
    ∃ I : Finset Pose, ∃ U : Pose → Set Pose, (∀ x, IsOpen (U x)) ∧ (S ⊆ ⋃ x ∈ I, U x) ∧
      ∀ p : Parameters (explicitKernel (pinned A) (twice_wiener A)), p.T ≤ 1 →
      ∀ x ∈ I, ∀ y ∈ U x, ∀ z ∈ U x, p.density y ≤ exp (ε/p.T)*p.density z := by
  have hH : 0 ≤ 4*Hscore := by unfold Hscore; positivity
  obtain ⟨I,hI⟩ := cover_compact hH he hS
  exact ⟨I,patches _ ε,patch_open _ _,hI,fun p ht _ _ _ hy _ hz =>
    patch_compare hy hz p ((wiener_legs A).scores p ht)⟩

theorem wiener_localization (p : Parameters (explicitKernel (pinned A) (twice_wiener A))) (ht : p.T ≤ 1) :
    let F := frame rfl (smooth_explicit _ (twice_wiener A)) p
    let C := tailFactor (4*Hscore)
    (∀ x, ∀ a ∈ Icc (0:ℝ) 1, p.density x ≤ p.density (dilate x a)) ∧
    p.law.real outside ≤ C*p.T ∧
    ∀ u : F.domain, squareOn outside (F.evaluation u) ≤
      C*p.T*‖F.evaluation u‖^2 + C*√(‖F.evaluation u‖^2*∑ i, ‖F.derivative i u‖^2) := by
  have hH : 0 ≤ 4*Hscore := by unfold Hscore; positivity
  have hh := smooth_explicit _ (twice_wiener A)
  have h := ((wiener_legs A).scores p ht).tail rfl hh ht hH
  refine ⟨?_,tail_constant (hvol := rfl) (p.regular rfl hh) outside _ h,h⟩
  intro x a ha
  exact (Real.log_le_log_iff (p.density_pos x) (p.density_pos _)).mp
    (le_of_mul_le_mul_left (contract_action (wiener_legs A) ht x ha) p.time)

end Trial
end Lift
end Vision
end BridgeSpectrum
