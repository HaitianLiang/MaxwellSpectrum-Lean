import CenterHeight

/-! A connected route from every limiting sector point to its well, with a polynomial density loss. -/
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

open Radial
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Wiener μ)

def wellAngle (a : ℝ) := (a+π/2)/2
def zone (a t : ℝ) : Prop := |t-a| ≤ π/2 ∧ |t-π/2| ≤ π/2
def roadFee (R T : ℝ) := exp (2*π*R)*(coarseFee R/T)^2

theorem zone_range {a t : ℝ} (hz : zone a t) : t ∈ Icc 0 π := by
  obtain ⟨h,k⟩ := abs_le.mp hz.2
  constructor <;> linarith

theorem zone_room {a : ℝ} {x : Pose} (hz : zone a x.2.2) : x ∈ chartRoom := by
  obtain ⟨h,k⟩ := zone_range hz
  change -π < x.2.2 ∧ x.2.2 < 2*π
  constructor <;> linarith [pi_pos]

theorem well_in_zone {a : ℝ} (ha : a = 0 ∨ a = π) : zone a (wellAngle a) := by
  rcases ha with rfl|rfl <;> simp only [zone,wellAngle,abs_le] <;>
    constructor <;> constructor <;> linarith [pi_pos]

theorem road_height {a t u T r R : ℝ} (ha : a = 0 ∨ a = π) (hz : zone a t)
    (hu : u ∈ uIcc t (wellAngle a)) (ht : 0 < T) (hr : |r| ≤ R) :
    bill a (π/2-T*r) u-bill a (π/2-T*r) t ≤ 2*π*R*T := by
  obtain ⟨h₁,h₂⟩ := zone_range hz
  obtain ⟨h₃,h₄⟩ := zone_range (well_in_zone ha)
  have h₅ := (uIcc_subset_Icc ⟨h₁,h₂⟩ ⟨h₃,h₄⟩) hu
  have hh : |(u-t)*r| ≤ π*R := by
    rw [abs_mul]
    exact mul_le_mul (abs_le.mpr ⟨by linarith [h₅.1],by linarith [h₅.2]⟩)
      hr (abs_nonneg _) pi_pos.le
  have hc : (u-t)*(u-wellAngle a) ≤ 0 := by
    rcases mem_uIcc.mp hu with h|h
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h.1) (sub_nonpos.mpr h.2)
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.2) (sub_nonneg.mpr h.1)
  unfold bill
  unfold wellAngle at hc
  linarith only [mul_le_mul_of_nonneg_right (abs_le.mp hh).2 ht.le,hc,sq_nonneg (u-t)]

theorem roadFee_pos (R : ℝ) {T : ℝ} (ht : 0 < T) : 0 < roadFee R T := by
  have := coarseFee_pos R
  unfold roadFee; positivity

theorem center_road (p : Parameters (visionKernel A)) {R a t u : ℝ}
    (ht : p.T ≤ 1) (hr : |p.tilt| ≤ R) (ha : a = 0 ∨ a = π) (hz : zone a t)
    (hu : u ∈ uIcc t (wellAngle a)) :
    p.density (target t) ≤ roadFee R p.T * p.density (target u) := by
  have h := road_height ha hz hu p.time hr
  have he : exp (-bill a p.angle t/p.T) ≤ exp (2*π*R)*exp (-bill a p.angle u/p.T) := by
    rw [← exp_add,exp_le_exp,← sub_le_iff_le_add,← sub_div,div_le_iff₀ p.time]
    unfold Parameters.angle; linarith
  refine (center_max A p ht hr ha hz.1 hz.2).trans ?_
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (centerScale_pos A p).le) (sq_nonneg _)).trans ?_
  refine le_trans (le_of_eq ?_)
    (mul_le_mul_of_nonneg_left (center_min A p ha u) (roadFee_pos R p.time).le)
  unfold roadFee; ring

def road (x : Pose) (a : ℝ) : Set Pose :=
  (dilate x '' Icc (0:ℝ) 1) ∪ (target '' uIcc x.2.2 (wellAngle a))

theorem road_info {x : Pose} {a : ℝ} (ha : a = 0 ∨ a = π) (hz : zone a x.2.2) :
    IsPreconnected (road x a) ∧ road x a ⊆ chartRoom ∧ x ∈ road x a ∧ target (wellAngle a) ∈ road x a := by
  have h₁ : Continuous (dilate x) := by unfold dilate; fun_prop
  have h₂ : Continuous target := by unfold target; fun_prop
  have h₃ : dilate x 0 = target x.2.2 := by simp [dilate,target]
  have h₄ : dilate x 1 = x := by simp [dilate]
  refine ⟨IsPreconnected.union (target x.2.2)
    ⟨0,left_mem_Icc.mpr zero_le_one,h₃⟩ (mem_image_of_mem _ left_mem_uIcc)
    (isPreconnected_Icc.image _ h₁.continuousOn) (isPreconnected_uIcc.image _ h₂.continuousOn),
    ?_,Or.inl ⟨1,right_mem_Icc.mpr zero_le_one,h₄⟩,Or.inr (mem_image_of_mem _ right_mem_uIcc)⟩
  rintro _ (⟨b,_,rfl⟩|⟨b,hb,rfl⟩)
  · exact zone_room (x := dilate x b) hz
  · have he := (uIcc_subset_Icc (zone_range hz) (zone_range (well_in_zone ha))) hb
    change -π < b ∧ b < 2*π
    constructor <;> linarith [he.1,he.2,pi_pos]

theorem road_density (p : Parameters (visionKernel A)) {R a : ℝ} {x : Pose}
    (ht : p.T ≤ 1) (hr : |p.tilt| ≤ R) (ha : a = 0 ∨ a = π) (hz : zone a x.2.2)
    {y : Pose} (hy : y ∈ road x a) : p.density x ≤ (1+roadFee R p.T)*p.density y := by
  have hc := (wiener_localization A p ht).1 x
  have hpos := roadFee_pos R p.time
  rcases hy with ⟨b,hb,rfl⟩|⟨u,hu,rfl⟩
  · exact (hc b hb).trans (le_mul_of_one_le_left (p.density_pos _).le (by linarith))
  · have h₀ := hc 0 (left_mem_Icc.mpr zero_le_one)
    rw [show dilate x 0 = target x.2.2 by simp [dilate,target]] at h₀
    exact h₀.trans ((center_road A p ht hr ha hz hu).trans
      (mul_le_mul_of_nonneg_right (by linarith) (p.density_pos _).le))

end Trial
end Lift
end Vision
end BridgeSpectrum
