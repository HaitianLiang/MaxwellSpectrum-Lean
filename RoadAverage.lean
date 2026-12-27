import SectorRoad

/-! Local representative at each angular well is a genuine anchor in the prescribed fundamental chart. -/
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

def Hbox := 4*Hscore

theorem Hbox_pos : 0 ≤ Hbox := by unfold Hbox Hscore; positivity

def nearWell (ε a : ℝ) := neighborhood Hbox ε (target (wellAngle a))
def wellMean (ε a : ℝ) := boxMean (nearWell ε a)

theorem anchor_well {ε a : ℝ} (he : 0 < ε) (ha : a = 0 ∨ a = π) :
    ∃ U : Anchor, U.mean = wellMean ε a := by
  let x := target (wellAngle a)
  have hs := radius_spec Hbox_pos he (zone_room (x := x) (well_in_zone ha))
  have hu : nearWell ε a ⊆ fundamental := by
    intro y hy
    have hh : ‖y-x‖ ≤ localRadius Hbox ε x := by
      rw [← dist_eq_norm]
      exact mem_closedBall.mp hy
    have hd : |y.2.2-wellAngle a| < 1/2 := (small_components hh).2.2.trans_lt hs.2.1
    rw [abs_lt] at hd
    change 0 ≤ y.2.2 ∧ y.2.2 < π
    rcases ha with rfl|rfl <;> unfold wellAngle at hd <;> constructor <;> linarith [pi_gt_three]
  have hc : IsCompact (nearWell ε a) := isCompact_closedBall _ _
  have hm : base.real (nearWell ε a) = volume.real (nearWell ε a) := by
    rw [base,measureReal_restrict_apply hc.measurableSet,inter_eq_self_of_subset_left hu]
  have hp : 0 < base.real (nearWell ε a) := hm.symm ▸ box_pos x hs.1
  let U : Anchor := ⟨_,hc,hp⟩
  refine ⟨U,?_⟩
  funext f
  change (∫ y in nearWell ε a, f.val y ∂base) / base.real (nearWell ε a) = _
  rw [hm,base,Measure.restrict_restrict_of_subset hu]
  rfl

theorem add_offset {B : Set Pose} (hb : IsCompact B) (f : smooth) (u v : ℝ) :
    (∫ y in B, (f.val y-v)^2) ≤
      2*(∫ y in B, (f.val y-u)^2) + 2*volume.real B*(u-v)^2 := by
  have hi (w : ℝ) : IntegrableOn (fun y => (f.val y-w)^2) B volume :=
    ((((test_C1 f).continuous).sub continuous_const).pow 2).continuousOn.integrableOn_compact hb
  have hj : IntegrableOn (fun _ => 2*(u-v)^2) B volume :=
    integrableOn_const.mpr (Or.inr hb.measure_lt_top)
  have h : (∫ y in B, (f.val y-v)^2) ≤ ∫ y in B, 2*(f.val y-u)^2 + 2*(u-v)^2 := by
    refine setIntegral_mono_on (hi v) (((hi u).const_mul _).add hj) hb.measurableSet ?_
    intro x _
    linarith only [sq_nonneg (f.val x-2*u+v)]
  rw [integral_add ((hi u).const_mul _) hj,integral_const_mul,setIntegral_const,smul_eq_mul] at h
  linarith only [h]

def roadCost (R ε T : ℝ) := exp (ε/T) * (1+roadFee R T) * exp (ε/T)

def offset {K : Kernel Pose} (p : Parameters K) (f : smooth) (v : ℝ) (z : Pose) :=
  p.density z*(f.val z-v)^2

theorem offset_cont {K : Kernel Pose} (p : Parameters K) (hK : SmoothKernel K)
    (f : smooth) (v : ℝ) : Continuous (offset p f v) :=
  (p.weight hK).C1.continuous.mul ((((test_C1 f).continuous).sub continuous_const).pow 2)

theorem offset_nn {K : Kernel Pose} (p : Parameters K) (f : smooth) (v : ℝ) (z : Pose) :
    0 ≤ offset p f v z := mul_nonneg (p.density_pos _).le (sq_nonneg _)

end Trial
end Lift
end Vision
end BridgeSpectrum
