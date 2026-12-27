import LayerCap

/-! Compare the two moving transition layers with periodized integrable densities. -/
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
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (B : PinnedGaussian μ)
    {t d : ℝ}
variable {C R r : ℝ} (g : Shape C)

def coverFee (C t a x : ℝ) := ENNReal.ofReal (C*rate ((a-x)/t))

theorem cover_meas (C t a : ℝ) : Measurable (coverFee C t a) :=
  (measurable_const.mul (rate_smooth.continuous.measurable.comp
    ((measurable_const.sub measurable_id).div_const t))).ennreal_ofReal

theorem cover_mass (hc : 0 < C) (ht : 0 < t) (a : ℝ) :
    (∫⁻ x, coverFee C t a x) = ENNReal.ofReal (C*t) := by
  have h : (∫ x, C*rate ((a-x)/t)) = C*t := by
    rw [integral_const_mul,integral_sub_left_eq_self (fun x => rate (x/t)) volume a,
      Measure.integral_comp_div rate t,rate_mass,smul_eq_mul,mul_one,abs_of_pos ht]
  have hi : Integrable (fun x => C*rate ((a-x)/t)) := by
    by_contra hn
    exact (mul_pos hc ht).ne' (h.symm.trans (integral_undef hn))
  rw [← h,ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun _ => (mul_pos hc (rate_pos _)).le)]
  rfl

def tiles (C t a x : ℝ) := ∑' j : ℤ, coverFee C t a (x+j*π)

theorem tile_meas (C t a : ℝ) : Measurable (tiles C t a) :=
  Measurable.ennreal_tsum fun _ => (cover_meas _ _ _).comp (measurable_id.add measurable_const)

theorem tile_mass (hc : 0 < C) (ht : 0 < t) (a : ℝ) :
    (∫⁻ x in Ico 0 π, tiles C t a x) = ENNReal.ofReal (C*t) := by
  have hm (j : ℤ) : Measurable (fun x : ℝ => coverFee C t a (x+j*π)) :=
    (cover_meas _ _ _).comp (measurable_id.add measurable_const)
  unfold tiles
  rw [lintegral_tsum (fun j => (hm j).aemeasurable),unfold_period]
  exact cover_mass hc ht a

theorem tile_at (C t a x : ℝ) (j : ℤ) :
    coverFee C t a (x+j*π) ≤ tiles C t a x := ENNReal.le_tsum
      (f := fun k : ℤ => coverFee C t a (x+k*π)) j

def covered (t r L : ℝ) : Prop := ∀ y ∈ Icc (-L) L,
    fee B g t r (moveAngle t y) ≤ ENNReal.ofReal (C*rate y) ∧
    fee B g t r (-(t*(r+y))) ≤ ENNReal.ofReal (C*rate y)

omit [IsProbabilityMeasure μ] in
theorem near_second (ht : 0 < t) (hr : |r| ≤ R)
    (hc : covered B g t r (2*(g.N+R)+R)) (x : ℝ) (j : ℤ)
    (hx : |x+j*π| ≤ 2*t*(g.N+R)) :
    fee B g t r x ≤ tiles C t (-(t*r)) x := by
  let y := (-(t*r)-(x+j*π))/t
  have hy : |y| ≤ 2*(g.N+R)+R := by
    rw [show y = -r-(x+j*π)/t by unfold y; field_simp; ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg,abs_div,abs_of_pos ht]
    have hh : |x+j*π| / t ≤ 2*(g.N+R) := (div_le_iff₀ ht).mpr (by linarith)
    linarith
  have he := (hc y (abs_le.mp hy)).2
  have hp : Function.Periodic (fee B g t r) π := fee_period B g t r
  have hi := hp.zsmul j x
  rw [zsmul_eq_mul] at hi
  rw [show -(t*(r+y)) = x+j*π by unfold y; field_simp; ring,hi] at he
  exact he.trans (tile_at _ _ _ _ j)

omit [IsProbabilityMeasure μ] in
theorem cover_both (ht : 0 < t) (hr : |r| ≤ R)
    (hc : covered B g t r (2*(g.N+R)+R)) (x : ℝ) (hx : x ∈ Ico 0 π) :
    fee B g t r x ≤ tiles C t (π/2) x + tiles C t (-(t*r)) x := by
  by_cases hs : x ∈ slender (2*t*(g.N+R))
  · rcases cover_windows _ (show x ∈ slender _ ∩ Ico 0 π from ⟨hs,hx⟩) with (h|h)|h
    · refine le_add_left (near_second B g ht hr hc x 0 ?_)
      obtain ⟨hl,hu⟩ := h
      simp only [Int.cast_zero,zero_mul,add_zero]
      rw [abs_le]; constructor <;> linarith
    · let y := (π/2-x)/t
      have hy : |y| ≤ 2*(g.N+R)+R := by
        obtain ⟨hl,hu⟩ := h
        have hp := mul_nonneg ht.le ((abs_nonneg _).trans hr)
        unfold y
        rw [abs_div,abs_of_pos ht,div_le_iff₀ ht,abs_le]
        constructor <;> linarith
      have he := (hc y (abs_le.mp hy)).1
      rw [show moveAngle t y = x by unfold moveAngle y; field_simp; ring] at he
      refine le_add_right (he.trans ?_)
      simpa [coverFee,y] using tile_at C t (π/2) x 0
    · refine le_add_left (near_second B g ht hr hc x (-1) ?_)
      obtain ⟨hl,hu⟩ := h
      rw [abs_le,Int.cast_neg,Int.cast_one]; constructor <;> linarith
  · simp [fee,slope_off g ht hr hs]

omit [IsProbabilityMeasure μ] in
theorem fee_budget (hC : 0 < C) (ht : 0 < t) (hr : |r| ≤ R)
    (hc : covered B g t r (2*(g.N+R)+R)) :
    (∫⁻ x in Ico 0 π, fee B g t r x) ≤ ENNReal.ofReal (2*C*t) := by
  refine (setLIntegral_mono' measurableSet_Ico (cover_both B g ht hr hc)).trans_eq ?_
  rw [lintegral_add_left (tile_meas _ _ _),tile_mass hC ht,tile_mass hC ht,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end Trial
end Lift
end Vision
end BridgeSpectrum
