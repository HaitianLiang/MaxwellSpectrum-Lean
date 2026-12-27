import CriticalPeak

/-! Width and angular mass of the two transition layers at scale T. -/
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

def windows (t x : ℝ) := Icc (x-t) (x+t)
def region (t : ℝ) := windows t 0 ∪ windows t (π/2) ∪ windows t π
def slender (t : ℝ) := {x : ℝ | |sin (2*x)| ≤ t}

theorem slender_meas (t : ℝ) : MeasurableSet (slender t) :=
  (isClosed_le (show Continuous (fun x : ℝ => |sin (2*x)|) by fun_prop) continuous_const).measurableSet

theorem region_meas (t : ℝ) : MeasurableSet (region t) :=
  (measurableSet_Icc.union measurableSet_Icc).union measurableSet_Icc

theorem close_sine {x y t : ℝ} (h : |sin (2*x)| ≤ t)
    (he : |sin (2*(x-y))| = |sin (2*x)|) (hx : |x-y| ≤ π/4) : x ∈ windows t y := by
  have ha := Real.mul_le_sin (abs_nonneg (2*(x-y))) (by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith)
  have hb : sin |2*(x-y)| ≤ t := by
    rw [← he] at h
    rcases le_total 0 (2*(x-y)) with h'|h'
    · rw [abs_of_nonneg h']; exact (le_abs_self _).trans h
    · rw [abs_of_nonpos h',sin_neg]; exact (neg_le_abs _).trans h
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at ha hb
  have hi : 1/2 ≤ 2/π := (le_div_iff₀ pi_pos).mpr (by linarith [pi_lt_four])
  have hw : |x-y| ≤ t := by
    linarith only [ha,hb,mul_le_mul_of_nonneg_right hi (abs_nonneg (x-y))]
  rw [abs_le] at hw
  exact ⟨by linarith [hw.1],by linarith [hw.2]⟩

theorem cover_windows (t : ℝ) : slender t ∩ Ico 0 π ⊆ region t := by
  rintro x ⟨hx,hl,hr⟩
  by_cases h : x ≤ π/4
  · exact Or.inl (Or.inl (close_sine hx (by rw [sub_zero])
      (by rw [sub_zero,abs_of_nonneg hl]; exact h)))
  by_cases h' : x ≤ 3*π/4
  · refine Or.inl (Or.inr (close_sine hx ?_ ?_))
    · rw [show 2*(x-π/2)=2*x-π by ring,sin_sub_pi,abs_neg]
    · rw [abs_le]; constructor <;> linarith
  · refine Or.inr (close_sine hx ?_ ?_)
    · rw [show 2*(x-π)=2*x-2*π by ring,sin_sub_two_pi]
    · rw [abs_le]; constructor <;> linarith

theorem region_volume {t : ℝ} (ht : 0 ≤ t) :
    volume (region t) ≤ ENNReal.ofReal (6*t) := by
  have h (y : ℝ) : volume (windows t y) = ENNReal.ofReal (2*t) := by
    rw [windows,Real.volume_Icc,show y+t-(y-t)=2*t by ring]
  refine (measure_union_le _ _).trans
    ((add_le_add (measure_union_le _ _) le_rfl).trans ?_)
  rw [h,h,h,← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

theorem gate_alternative {T R r x : ℝ} (ht : 0 < T) (hr : |r| ≤ R)
    (hx : x ∈ region T) :
    (|winding (x-0) 0 - π/2| ≤ (T/2)*(2*(1+R))) ∨
    ∃ n : ℤ, |winding (x-(π/2-T*r)) n - π/2| ≤ (T/2)*(2*(1+R)) := by
  have h := mul_le_mul_of_nonneg_left hr ht.le
  rw [← abs_of_pos ht,← abs_mul,abs_of_pos ht] at h
  rw [abs_le] at h
  rcases hx with ((⟨ha,hb⟩|⟨ha,hb⟩)|⟨ha,hb⟩)
  · right; refine ⟨1,?_⟩
    norm_num [winding,abs_le]; constructor <;> linarith
  · left
    norm_num [winding,abs_le]
    constructor <;> linarith
  · right; refine ⟨0,?_⟩
    norm_num [winding,abs_le]; constructor <;> linarith

end Trial
end Lift
end Vision
end BridgeSpectrum
