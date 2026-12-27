import DiffTilt

/-! Unfolding and refolding against a common angular Gaussian reference. The denominator counts each lattice orbit exactly once. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


def leg (y b : Coord n) (k : Shift n) := b + (shift k - y)

theorem leg_project (y b : Coord n) (k : Shift n) :
    project (y + leg y b k) = project b := by
  have h : y + leg y b k = b + shift k := by unfold leg; abel
  rw [h,shift_project]

def refold (t : ℝ) (y : Coord n) (f : Coord n → ℝ≥0∞) (b : Coord n) :=
  ∑' k : Shift n, radial t (leg y b k) * (f (leg y b k) / wrapped t b)

theorem refold_meas (t : ℝ) (y : Coord n) {f : Coord n → ℝ≥0∞} (hf : Measurable f) :
    Measurable (refold t y f) := by
  refine Measurable.ennreal_tsum fun k => ?_
  have h : Measurable (fun b => leg y b k) := measurable_id.add_const _
  exact ((radial_meas t).comp h).mul ((hf.comp h).div (wrapped_meas t))

theorem refold_term {t : ℝ} (ht : 0 < t) {y : Coord n} (hy : ∑ i, y i = 0)
    {f : Coord n → ℝ≥0∞} (hf : Measurable f) (k : Shift n) :
    (∫⁻ b, radial t (leg y b k) * (f (leg y b k) / wrapped t b) ∂angleLaw n t) =
    ∫⁻ d, radial t (d+y+shift (-k)) * (f d / wrapped t (d+y)) ∂angleLaw n t := by
  have hz : ∑ i, (shift k - y) i = 0 := by simp [sum_sub_distrib,shift_sum,hy]
  have hm : Measurable (fun d => f d / wrapped t (d+y)) :=
    hf.div ((wrapped_meas t).comp (measurable_id.add_const y))
  have h := angle_translate ht hz hm
  have he : shift (-k) = -shift k := by
    apply eq_neg_of_add_eq_zero_left
    rw [← shift_add,neg_add_cancel,shift_zero]
  have h₁ (d : Coord n) : d + (shift k - y) + y = d + shift k := by abel
  have h₂ (d : Coord n) : d - (shift k - y) = d+y+shift (-k) := by rw [he]; abel
  simp only [h₁,wrapped_periodic,h₂] at h
  exact h

theorem refold_identity {t : ℝ} (ht : 0 < t) {y : Coord n} (hy : ∑ i, y i = 0)
    {f : Coord n → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ b, refold t y f b ∂angleLaw n t) = ∫⁻ d, f d ∂angleLaw n t := by
  have h (k : Shift n) : Measurable (fun b => radial t (leg y b k) *
      (f (leg y b k) / wrapped t b)) := by
    have hk : Measurable (fun b => leg y b k) := measurable_id.add_const _
    exact ((radial_meas t).comp hk).mul ((hf.comp hk).div (wrapped_meas t))
  have h' (k : Shift n) : Measurable (fun d => radial t (d+y+shift (-k)) *
      (f d / wrapped t (d+y))) :=
    ((radial_meas t).comp (by fun_prop)).mul
      (hf.div ((wrapped_meas t).comp (measurable_id.add_const y)))
  unfold refold
  rw [lintegral_tsum (fun k => (h k).aemeasurable)]
  simp_rw [refold_term ht hy hf]
  rw [← lintegral_tsum (fun k => (h' k).aemeasurable)]
  refine lintegral_congr fun d => ?_
  have he : (∑' k : Shift n, radial t (d+y+shift (-k))) = wrapped t (d+y) :=
    (Equiv.neg (Shift n)).tsum_eq (fun k => radial t (d+y+shift k))
  rw [ENNReal.tsum_mul_right,he,ENNReal.mul_div_cancel (wrapped_range ht _).1.ne'
    (wrapped_range ht _).2.ne]

end Roots
end MaxwellNetwork
