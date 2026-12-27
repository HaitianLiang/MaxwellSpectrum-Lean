import RoadAverage

/-! Local control by the fixed angular well on all boxes of the limiting closed sector. -/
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

open Metric Radial
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Wiener μ)

theorem road_box {x : Pose} {a ε : ℝ} (he : 0 < ε) (ha : a = 0 ∨ a = π)
    (hz : zone a x.2.2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : Parameters (visionKernel A)) {R : ℝ}, p.T ≤ 1 → |p.tilt| ≤ R →
      ∀ f : smooth, (∫ y in neighborhood Hbox ε x, offset p f (wellMean ε a f) y) ≤
        C * roadCost R ε p.T * dirichlet p f := by
  let B := neighborhood Hbox ε x
  have hB : IsCompact B := isCompact_closedBall _ _
  have hb := radius_spec Hbox_pos he (zone_room hz)
  obtain ⟨hc,hu,hx,hy⟩ := road_info ha hz
  obtain ⟨C,hC,hlocal⟩ := hb.2.2.2
  obtain ⟨D,hD,hlink⟩ := link_connected Hbox_pos he hu hc hx hy
  have hv : 0 < volume.real B := box_pos _ hb.1
  refine ⟨2*C+2*volume.real B*D,by positivity,?_⟩
  intro p R ht hr f
  have hK : SmoothKernel (visionKernel A) := smooth_explicit _ _
  have hs : Scores p Hbox := (wiener_legs A).scores p ht
  let L := 1+roadFee R p.T
  let E := centerCost p ε f
  let u := boxMean B f
  let v := wellMean ε a f
  have hl : 1 ≤ L := le_add_of_nonneg_right (roadFee_pos R p.time).le
  have hL : 0 < L := zero_lt_one.trans_le hl
  have hm : 0 ≤ p.density x/L := div_nonneg (p.density_pos _).le hL.le
  have hk : p.density x/L * (u-v)^2 ≤ D * E :=
    hlink rfl hK p hs _ hm (fun _ hz' => (div_le_iff₀ hL).mpr
      ((road_density A p ht hr ha hz hz').trans (mul_comm _ _).le)) f
  have hkv : p.density x * (u-v)^2 ≤ L*(D*E) := by
    rw [← mul_div_right_comm] at hk
    exact ((div_le_iff₀ hL).mp hk).trans (mul_comm _ _).le
  have hp : 0 ≤ E := mul_nonneg (exp_pos _).le (energy_pos_weak p f)
  have hj : p.density x * (∫ y in B, (f.val y-u)^2) ≤ L*(C*E) :=
    (hlocal rfl hK p hs f).trans (le_mul_of_one_le_left (mul_nonneg hC.le hp) hl)
  have hmain : p.density x * (∫ y in B, (f.val y-v)^2) ≤
      (2*C+2*volume.real B*D)*L*E := by
    have h₁ := mul_le_mul_of_nonneg_left (add_offset hB f u v) (p.density_pos x).le
    linarith only [h₁,hj,mul_le_mul_of_nonneg_left hkv hv.le]
  let Z := exp (ε/p.T)
  have hw : (∫ y in B, offset p f v y) ≤ ∫ y in B, (Z*p.density x)*(f.val y-v)^2 := by
    refine setIntegral_mono_on ((offset_cont p hK f v).continuousOn.integrableOn_compact hB)
      ((continuous_const.mul ((((test_C1 f).continuous).sub continuous_const).pow 2)).continuousOn.integrableOn_compact hB)
      hB.measurableSet ?_
    intro y h
    exact mul_le_mul_of_nonneg_right
      (patch_compare (hb.2.2.1 h) (patch_self Hbox_pos he x) p hs) (sq_nonneg _)
  rw [integral_const_mul,mul_assoc] at hw
  exact hw.trans ((mul_le_mul_of_nonneg_left hmain (show 0 ≤ Z from (exp_pos _).le)).trans
    (le_of_eq (by unfold E centerCost Z L roadCost; ring)))

end Trial
end Lift
end Vision
end BridgeSpectrum
