import ArcBlock

/-! Choose the length of each perturbation at the inverse spatial scale. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


theorem arc_scale {R : ℝ} (hr : 1 ≤ R) : ∃ m : ℕ, R ≤ 2^m ∧ (2:ℝ)^m ≤ 2*R := by
  classical
  have ha : ∃ m : ℕ, R ≤ 2^m :=
    (pow_unbounded_of_one_lt R (by norm_num : (1:ℝ)<2)).imp fun _ h => h.le
  refine ⟨Nat.find ha,Nat.find_spec ha,?_⟩
  cases he : Nat.find ha with
  | zero => simp; linarith
  | succ m =>
    have h := not_le.mp (Nat.find_min ha (show m < Nat.find ha by omega))
    rw [pow_succ]; linarith

def arcPhase (m : ℕ) (b : Bool) (i j : Fin n) (s u : ℝ) := 2*π*ray i j*s*arcRamp m b u

theorem arc_phase_cont (m : ℕ) (b : Bool) (i j : Fin n) (s : ℝ) :
    Continuous (arcPhase m b i j s) := by
  unfold arcPhase arcRamp arcDist
  cases b <;> simp only [Bool.false_eq_true,if_true,if_false] <;> fun_prop

def arcRate := 8*(2*π)^2
theorem arcRate_pos : 0 < arcRate := by unfold arcRate; positivity

theorem arc_phase_cost (hn : 3 ≤ n) {R : ℝ} (hr : 1 ≤ R) {m : ℕ} (hm : R ≤ 2^m)
    (b : Bool) (i j : Fin n) (s : ℝ) :
    arcEnergy (arcPhase m b i j s) ≤ arcRate*s^2*(1/R) := by
  have hr' : 0 < R := by linarith
  let I := if b then Icc (1-1/R) 1 else Icc 0 (1/R)
  have hi : MeasurableSet I := by unfold I; split <;> exact measurableSet_Icc
  let C := (2*π)^2*s^2
  have hv : volume.real I = 1/R := by
    unfold I
    split <;> rw [Real.volume_real_Icc] <;> simp [max_eq_left,hr'.le]
  have hi' : IntegrableOn (I.indicator fun _ => C) unitTime :=
    (integrableOn_const.mpr (Or.inr (by simp [unitTime]))).indicator hi
  have hl := setIntegral_mono_on ((arc_phase_cont m b i j s).pow 2).integrableOn_Icc hi'
    measurableSet_Icc (by
      intro u hu
      have h₀ : 0 ≤ arcDist b u := by cases b <;> simp [arcDist] <;> linarith [hu.1,hu.2]
      by_cases hx : u ∈ I
      · rw [Set.indicator_of_mem hx]
        have ha : arcRamp m b u ≤ 1 := max_le zero_le_one (sub_le_self _ (by positivity))
        have hb : 0 ≤ arcRamp m b u := le_max_left _ _
        unfold arcPhase C
        rw [mul_pow,mul_pow,mul_pow]
        exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hb ha)).trans
          (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity)
            (by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (ray_regular hn i j).1.le)) (sq_nonneg _))
      have h₁ : 1/R ≤ arcDist b u := by
        by_contra! h
        apply hx
        cases b <;> simp only [I,arcDist,Bool.false_eq_true,if_true,if_false] at h ⊢ <;>
          constructor <;> linarith [hu.1,hu.2]
      have h₂ := (div_le_iff₀ hr').mp h₁
      have h₃ : 1-(2:ℝ)^m*arcDist b u ≤ 0 := by linarith [mul_le_mul_of_nonneg_right hm h₀]
      simp [arcPhase,arcRamp,max_eq_left h₃,Set.indicator_of_not_mem hx])
  unfold arcEnergy arcRate
  refine (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ)≤8)).trans ?_
  rw [setIntegral_indicator hi,setIntegral_const,smul_eq_mul]
  have hμ : volume.real (unitTime ∩ I) ≤ 1/R := hv ▸ measureReal_mono inter_subset_right
    (by unfold I; split <;> simp)
  unfold C
  linarith only [mul_le_mul_of_nonneg_right hμ (show 0 ≤ (2*π)^2*s^2 by positivity)]

theorem arc_pin_cont (t : ℝ) (y d : Coord n) (w : Forest n) (i : Fin n) :
    Continuous (pinnedPhase t y d w i) := by
  unfold pinnedPhase fluct center
  have h (j : Fin n) : Continuous (pinnedPath.path (w j)) := pinnedPath.cont _
  fun_prop

end Roots
end MaxwellNetwork
