import SplitSemigroup
import TimeReduction

/-! Symmetry, joint measurability and the semigroup law on the full space of poses. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
open Pair.Rotating
namespace Sew
open scoped ENNReal
namespace Regularity
open Metric

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (B : PinnedGaussian μ)
    [IsProbabilityMeasure μ] (hB : BridgeLaw B) {s t : ℝ}

include hB

theorem transition_pair (hs : 0 < s) (ht : 0 < t) (p z : Pose) :
    (∫⁻ y, transition B s p y * transition B t z y ∂base) = transition B (s+t) p z := by
  let w : Pose := (z.1-p.1,z.2.1-p.2.1,z.2.2)
  change _ = transition B (s+t) p z
  have e : transition B (s+t) p z = transition B (s+t) (target p.2.2) w := by
    simp [w,transition,target]
  rw [e,← Cut.bridge_steps B hB hs ht,change_chart ((transition_meas B _ _).mul
    (transition_meas B _ _)), change_chart ((transition_meas B _ _).mul (transition_meas B _ _))]
  apply lintegral_congr
  intro θ
  rw [← lintegral_add_right_eq_self (fun q : Point =>
    transition B s p (pose q θ)*transition B t z (pose q θ)) (p.1,p.2.1)]
  apply lintegral_congr
  intro q
  simp only [transition,pose,Prod.fst_add,Prod.snd_add,add_sub_cancel_right,target,w,sub_zero,
    show q.1+p.1-z.1=q.1-(z.1-p.1) by ring,show q.2+p.2.1-z.2.1=q.2-(z.2.1-p.2.1) by ring]

theorem transition_symm (ht : 0 < t) (p z : Pose) :
    transition B t p z = transition B t z p := by
  have h := transition_pair B hB (half_pos ht) (half_pos ht)
  rw [add_halves] at h
  rw [← h,← h z p]
  exact lintegral_congr fun _ => mul_comm _ _

theorem transition_cont (ht : 0 < t) (p : Pose) : Continuous (transition B t p) := by
  have hs := twice_of_bridge B hB
  have e : transition B t p = fun y => ENNReal.ofReal
      (profile B t p.2.2 (y.1-p.1,y.2.1-p.2.1,y.2.2)) :=
    funext fun y => (ENNReal.ofReal_toReal (transition_finite B hs ht p y)).symm
  rw [e]
  exact ENNReal.continuous_ofReal.comp ((hs _ ht p.2.2).continuous.comp (show Continuous
    (fun y : Pose => (y.1-p.1,y.2.1-p.2.1,y.2.2)) by fun_prop))

theorem transition_joint (ht : 0 < t) : Measurable (Function.uncurry (transition B t)) := by
  apply measurable_uncurry_of_continuous_of_measurable _ (transition_meas B t)
  intro y
  simp_rw [fun z => transition_symm B hB ht z y]
  exact transition_cont B hB ht y

theorem chapman_kolmogorov (hs : 0 < s) (ht : 0 < t) (p z : Pose) :
    (∫⁻ y, transition B s p y * transition B t y z ∂base) = transition B (s+t) p z := by
  simp_rw [fun y => transition_symm B hB ht y z]
  exact transition_pair B hB hs ht p z

theorem leg_martingale {u v t : ℝ} (huv : u < v) (hv : 2*v < t) (d : ℝ) (z : Pose) :
    (∫ y, legAt B t d v y ∂flow B z (v-u)) = legAt B t d u z := by
  rw [flow,if_neg (sub_pos.mpr huv).ne',legAt,legAt,
    Cut.action B hB (twice_of_bridge B hB) (sub_pos.mpr hv) (by linarith),
    show t-2*v+2*(v-u)=t-2*u by ring]

end Regularity
end Sew
end Lift
end Vision
end BridgeSpectrum
