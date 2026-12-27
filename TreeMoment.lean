import BinaryGauss
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! A summable exceptional-set estimate for the largest level increments. -/
noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal
namespace BridgeSpectrum
namespace Vision
namespace Lift
namespace Sew
namespace WienerTree

def cost : ℕ → Tree → ℝ
  | 0, w => (w [])^4
  | n+1,w => (cost n (child false w) + cost n (child true w))/4

theorem cost_nn (n : ℕ) (w : Tree) : 0 ≤ cost n w := by
  induction n generalizing w with
  | zero => exact by rw [cost]; positivity
  | succ n ih => rw [cost]; exact div_nonneg (add_nonneg (ih _) (ih _)) (by norm_num)

theorem cost_meas (n : ℕ) : Measurable (cost n) := by
  induction n with
  | zero => exact (measurable_pi_apply []).pow_const 4
  | succ n ih => exact ((ih.comp (child_meas false)).add (ih.comp (child_meas true))).div_const _

theorem cost_integral (n : ℕ) : Integrable (cost n) source ∧
    (∫ w, cost n w ∂source) = (1/2:ℝ)^n * (3/16) := by
  induction n with
  | zero =>
    obtain ⟨h₁,h₂⟩ := fourth_gaussian (v := 1/4) node_law
    refine ⟨h₁,?_⟩
    simp only [cost]
    rw [h₂]
    norm_num
  | succ n ih =>
    have hi (b : Bool) : Integrable (fun w => cost n (child b w)) source :=
      ((show MeasurePreserving (child b) source source from
        ⟨child_meas b,child_law b⟩).integrable_comp (cost_meas n).aestronglyMeasurable).mpr ih.1
    have he (b : Bool) : (∫ w, cost n (child b w) ∂source) = (1/2:ℝ)^n * (3/16) := by
      rw [← integral_map (child_meas b).aemeasurable
        ((cost_meas n).aestronglyMeasurable),child_law,ih.2]
    refine ⟨((hi false).add (hi true)).div_const 4,?_⟩
    simp only [cost]
    rw [integral_div,integral_add (hi false) (hi true),he,he]
    ring

def spike (n : ℕ) := {w : Tree | ((9/10:ℝ)^n)^4 ≤ cost n w}

theorem spike_bound (n : ℕ) : source.real (spike n) ≤ ((1/2)/(9/10:ℝ)^4)^n * (3/16) := by
  have hh := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall (cost_nn n)) (cost_integral n).1 (((9/10:ℝ)^n)^4)
  rw [(cost_integral n).2] at hh
  rw [div_pow,div_mul_eq_mul_div,← pow_mul,mul_comm 4, pow_mul, le_div_iff₀ (by positivity),mul_comm]
  exact hh

def tame : Set Tree := {w | ∀ᶠ n in atTop, w ∉ spike n}

theorem tame_meas : MeasurableSet tame := by
  have he : tame = ⋃ N : ℕ, ⋂ n ≥ N, (spike n)ᶜ := by
    ext x
    simp [tame,eventually_atTop]
  rw [he]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun n =>
    MeasurableSet.iInter fun _ => (measurableSet_le measurable_const (cost_meas n)).compl

theorem tame_full : ∀ᵐ w ∂source, w ∈ tame := by
  have hs : Summable (fun n => source.real (spike n)) :=
    Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) spike_bound
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _)
  apply ae_eventually_not_mem
  have hh := ENNReal.ofReal_tsum_of_nonneg (fun n => measureReal_nonneg) hs
  simp only [Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)] at hh
  rw [← hh]
  exact ENNReal.ofReal_ne_top

end WienerTree
end Sew
end Lift
end Vision
end BridgeSpectrum
