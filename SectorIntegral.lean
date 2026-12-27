import BridgeMoment
import LiftLimit

/-! Averages over path noise and separation of the two surviving lifts. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
open Pair.Rotating

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def contribution (T d : ℝ) (j : ℤ) (S : Set ℝ) (β : ℝ → ℝ) :=
  S.indicator (fun _ => score (liftPath T (winding d j) β)) (liftPath T (winding d j) β (1/2))

theorem contribution_bounds (T d : ℝ) (j : ℤ) (S : Set ℝ) (β : ℝ → ℝ) :
    0 ≤ contribution T d j S β ∧
    contribution T d j S β ≤ score (liftPath T (winding d j) β) := by
  unfold contribution
  by_cases h : liftPath T (winding d j) β (1/2) ∈ S
  · rw [indicator_of_mem h]; exact ⟨score_nn _,le_rfl⟩
  · rw [indicator_of_not_mem h]; exact ⟨le_rfl,score_nn _⟩

namespace Noise
variable (B : Noise μ)

def average (T d : ℝ) (j : ℤ) (S : Set ℝ) := ∫ ω, contribution T d j S (B.path ω) ∂μ
def ceiling (j : ℤ) := ∫ ω, B.major j ω ∂μ

omit [IsProbabilityMeasure μ] in
theorem measurable_term (T d : ℝ) (j : ℤ) {S : Set ℝ} (hS : MeasurableSet S) :
    Measurable (fun ω => contribution T d j S (B.path ω)) := by
  have hx : Measurable (fun ω => liftPath T (winding d j) (B.path ω) (1/2)) :=
    measurable_const.add (measurable_const.mul (B.at_time _))
  exact (B.score_measurable T (winding d j)).indicator (hS.preimage hx)

omit [IsProbabilityMeasure μ] in
theorem ceiling_nn (j : ℤ) : 0 ≤ B.ceiling j := by
  apply integral_nonneg
  intro ω
  have := mass4_nn (B.path ω)
  unfold major; positivity

theorem ceiling_eq (j : ℤ) : B.ceiling j =
    16384*(1+(8+32*(j:ℝ)^2)+(∫ ω, mass4 (B.path ω) ∂μ)) := by
  unfold ceiling major
  rw [integral_const_mul,integral_add (integrable_const _) B.integrable_mass]
  simp

theorem average_bound {T d : ℝ} (ht : 0 ≤ T) (ht' : T ≤ 1) (ha : |d-π/2| ≤ 1/16)
    (j : ℤ) (S : Set ℝ) : 0 ≤ B.average T d j S ∧ B.average T d j S ≤ B.ceiling j := by
  have h (ω : Ω) := contribution_bounds T d j S (B.path ω)
  exact ⟨integral_nonneg (fun ω => (h ω).1),
    integral_mono_of_nonneg (Eventually.of_forall fun ω => (h ω).1) (B.major_int _)
      ((B.uniform_score ht ht' ha j).mono fun ω hω => (h ω).2.trans hω)⟩

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {T d : ι → ℝ}

theorem average_limit (ht : Tendsto T l (𝓝[>] 0)) (hd : Tendsto d l (𝓝 (π/2)))
    (j : ℤ) (S : ι → Set ℝ) (hs : ∀ i, MeasurableSet (S i)) {v : ℝ}
    (hv : ∀ ω, Tendsto (fun i => contribution (T i) (d i) j (S i) (B.path ω)) l (𝓝 v)) :
    Tendsto (fun i => B.average (T i) (d i) j (S i)) l (𝓝 v) := by
  obtain ⟨ht',ht₀⟩ := tendsto_nhdsWithin_iff.mp ht
  have ha := ((hd.sub_const (π/2)).abs).eventually (gt_mem_nhds
    (by norm_num : |π/2-π/2| < 1/16))
  have h : Tendsto (fun i => B.average (T i) (d i) j (S i)) l (𝓝 (∫ _ : Ω, v ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (B.major j)
      (Eventually.of_forall fun i => (B.measurable_term _ _ _ (hs i)).aestronglyMeasurable) ?_
      (B.major_int _) (Eventually.of_forall hv)
    filter_upwards [ht₀,ht'.eventually (gt_mem_nhds zero_lt_one),ha] with i hi hi' hdi
    filter_upwards [B.uniform_score (le_of_lt hi) (le_of_lt hi') (le_of_lt hdi) j] with ω hω
    have h := contribution_bounds (T i) (d i) j (S i) (B.path ω)
    rw [Real.norm_eq_abs,abs_of_nonneg h.1]
    exact h.2.trans hω
  simpa using h

theorem zero_limit (ht : Tendsto T l (𝓝[>] 0)) (hd : Tendsto d l (𝓝 (π/2))) (b : Bool) :
    Tendsto (fun i => B.average (T i) (d i) 0 (sector (d i) b)) l (𝓝 (if b then Pair.prW else 0)) := by
  apply B.average_limit ht hd 0 _ (fun i => sector_borel _ b)
  intro ω
  have hw : Tendsto (fun i => winding (d i) 0) l (𝓝 (π/2)) := by simpa [winding] using hd
  have ht' := (tendsto_nhdsWithin_iff.mp ht).1
  have hx := path_limit ht' hw (B.path ω) (1/2)
  rw [show π/2*(1/2) = π/4 by ring] at hx
  have hl := score_limit ht' hw (Or.inl rfl) (B.cont ω)
  cases b
  · apply (tendsto_const_nhds (x := (0:ℝ))).congr'
    filter_upwards [enters hd hx] with i hi
    simp [contribution,sector,Set.indicator,hi,-one_div]
  · apply hl.congr'
    filter_upwards [enters hd hx] with i hi
    simp [contribution,sector,Set.indicator,hi,-one_div]

theorem negative_limit (ht : Tendsto T l (𝓝[>] 0)) (hd : Tendsto d l (𝓝 (π/2))) (b : Bool) :
    Tendsto (fun i => B.average (T i) (d i) (-1) (sector (d i) b)) l (𝓝 (if b then 0 else Pair.prW)) := by
  apply B.average_limit ht hd (-1) _ (fun i => sector_borel _ b)
  intro ω
  have hw : Tendsto (fun i => winding (d i) (-1)) l (𝓝 (-(π/2))) := by
    simpa [winding,show π/2 + -π = -(π/2) by ring] using hd.add_const (((-1:ℤ):ℝ)*π)
  have ht' := (tendsto_nhdsWithin_iff.mp ht).1
  have hx := path_limit ht' hw (B.path ω) (1/2)
  rw [show -(π/2)*(1/2) = -(π/4) by ring] at hx
  have hl := score_limit ht' hw (Or.inr rfl) (B.cont ω)
  cases b
  · apply hl.congr'
    filter_upwards [leaves hd hx] with i hi
    simp [contribution,sector,Set.indicator,hi,-one_div]
  · apply (tendsto_const_nhds (x := (0:ℝ))).congr'
    filter_upwards [leaves hd hx] with i hi
    simp [contribution,sector,Set.indicator,hi,-one_div]

end Noise

end Lift
end Vision
end BridgeSpectrum

