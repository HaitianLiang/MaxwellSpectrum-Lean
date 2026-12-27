import MassPenalty

/-! A nonasymptotic large-deviation bound for every angular event under the pinned law. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


def angularEvent (S : Set (Torus n)) : Set (State n) := (fun x : State n => x.val.1) ⁻¹' S

theorem event_meas {S : Set (Torus n)} (hS : MeasurableSet S) : MeasurableSet (angularEvent S) :=
  measurable_subtype_coe.fst hS

def signal (S : Set (Torus n)) := S.indicator (fun _ => (1:ℝ≥0∞))

theorem event_formula (hn : 3 ≤ n) {T : ℝ} (ht : 0 < T) (b : Coord n)
    {S : Set (Torus n)} (hS : MeasurableSet S) :
    massFactor hn T b * midBridge hn T (b,0) (angularEvent S) =
      ∫⁻ x, stdWeight x * (angularSum hn (T/2) b (offset (T/2) x) *
        signal S (project (offset (T/2) x))) := by
  have hg : Measurable (signal S) := measurable_const.indicator hS
  have he : (fun x : State n => signal S x.val.1) = (angularEvent S).indicator (fun _ => (1:ℝ≥0∞)) := by
    funext x
    by_cases hx : x.val.1 ∈ S
    · exact (Set.indicator_of_mem hx _).trans
        (Set.indicator_of_mem (show x ∈ angularEvent S from hx) (fun _ => (1:ℝ≥0∞))).symm
    exact (Set.indicator_of_not_mem hx _).trans
      (Set.indicator_of_not_mem (show x ∉ angularEvent S from hx) (fun _ => (1:ℝ≥0∞))).symm
  have h := angular_formula hn ht b hg
  have hm : Measurable (fun y => angularSum hn (T/2) b y * signal S (project y)) :=
    (angular_meas hn _ _).mul (hg.comp project_meas)
  have hm' := hm.comp (offset_meas (T/2))
  simp only [Function.comp_def] at hm'
  rw [he,lintegral_indicator (event_meas hS),setLIntegral_const,one_mul,angleLaw,
    lintegral_map hm (offset_meas _),vector_density,
    lintegral_withDensity_eq_lintegral_mul _ stdWeight_meas hm'] at h
  exact h

def highCost (b : Coord n) (S : Set (Torus n)) (H : ℝ) : Prop :=
  ∀ y, project y ∈ S → ∀ k : Shift n, H ≤ lengthSq y + lengthSq (leg y b k)

def ratioCost (n : ℕ) := gaussianFactor n * integerBound 1 ^ n * lossConst n

theorem pointwise_penalty (hn : 3 ≤ n) {t η H a : ℝ} {b : Coord n} {S : Set (Torus n)}
    (ht : 0 < t) (hu : speed n t ≤ 1) (he : 0 < η) (he' : η ≤ 1)
    (hs : t ≤ η) (ha : a = (1-η)*H) (h : highCost b S H) (x : Coord n) :
    ENNReal.ofReal t ^ n * (stdWeight x * (angularSum hn t b (offset t x) *
        signal S (project (offset t x)))) ≤
      prefloor n t * (ratioCost n * ENNReal.ofReal (exp (-a/(2*t)))) * radial η⁻¹ x := by
  let y := offset t x
  by_cases hy : project (offset t x) ∈ S
  · rw [signal,Set.indicator_of_mem hy,mul_one,angularSum,← ENNReal.tsum_mul_left,
      ← ENNReal.tsum_mul_left]
    let C := prefloor n t * (gaussianFactor n * ENNReal.ofReal (exp (-a/(2*t))) * lossConst n)
        * radial η⁻¹ x
    have hb (k : Shift n) :
        ENNReal.ofReal t ^ n * (stdWeight x * sliceTerm hn t b y k) ≤
          C * radial 1 ((b-y)+shift k) := by
      have hw := leg_penalty ht he he' hs ha x (leg y b k) (h y hy k)
      have hv := slice_upper hn ht hu y (leg y b k)
      have hl : leg y b k = (b-y)+shift k := by unfold leg; abel
      unfold sliceTerm
      have hm := mul_le_mul' hw hv
      refine le_trans (le_of_eq ?_) (le_trans hm (le_of_eq ?_))
      · ac_rfl
      unfold C prefloor
      rw [hl]
      ac_rfl
    refine le_trans (ENNReal.tsum_le_tsum hb) ?_
    rw [ENNReal.tsum_mul_left]
    refine (mul_le_mul_left' (wrapped_bound (n := n) one_pos (b-y)) C).trans (le_of_eq ?_)
    unfold C ratioCost
    ac_rfl
  rw [signal,Set.indicator_of_not_mem hy,mul_zero,mul_zero,mul_zero]
  exact zero_le _

end Roots
end MaxwellNetwork
