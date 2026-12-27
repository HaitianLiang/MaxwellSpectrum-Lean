import PeakFinite

/-! Construct the normalized midpoint model on the fundamental domain from an explicit probability density. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
open Pair.Rotating

namespace Sew
open scoped ENNReal

open Radial

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  (B : PinnedGaussian μ) [IsProbabilityMeasure μ]

def Twice (B : PinnedGaussian μ) : Prop :=
  ∀ t, 0 < t → ∀ a, ContDiff ℝ 2 (profile B t a)

theorem transition_pos {t : ℝ} (ht : 0 < t) (p z : Pose) :
    0 < transition B t p z := series_pos B (by positivity : 0 < 2*t) _ _ _

theorem transition_finite (h : Twice B) {t : ℝ} (ht : 0 < t) (p z : Pose) :
    transition B t p z ≠ ⊤ := series_finite B ht _ (h t ht _).continuous _ _

theorem bounded_leg (h : Twice B) {t : ℝ} (ht : 0 < t) (p : Pose) :
    ∃ M : ℝ, ∀ᵐ z ∂base, transition B t p z ≤ ENNReal.ofReal M := by
  have hg : Continuous (fun x => profile B t p.2.2 (target x)) :=
    (h t ht _).continuous.comp (show Continuous target by unfold target; fun_prop)
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := π)).bddAbove_image hg.continuousOn
  refine ⟨M,?_⟩
  filter_upwards [ae_restrict_mem (μ := (volume : Measure Pose)) fundamental_measurable] with z hz
  have hx : z.2.2 ∈ Icc (0:ℝ) π := ⟨hz.1,hz.2.le⟩
  have hm : profile B t p.2.2 (target z.2.2) ≤ M := hM (mem_image_of_mem _ hx)
  apply le_trans (peak_bound B (by positivity : 0 < 2*t) _ _ _)
  rw [← ENNReal.ofReal_toReal (series_finite B ht p.2.2 (h t ht _).continuous z.2.2 (0,0))]
  exact ENNReal.ofReal_le_ofReal hm

theorem product_mass (h : Twice B) {t : ℝ} (ht : 0 < t) (a b : Pose) :
    (∫⁻ z, transition B t a z * transition B t b z ∂base) ∈ Ioo 0 ⊤ := by
  constructor
  · apply pos_iff_ne_zero.mpr
    intro hz
    have hzero := (lintegral_eq_zero_iff ((transition_meas B t a).mul
      (transition_meas B t b))).mp hz
    have ha : transition B t a =ᵐ[base] 0 := by
      filter_upwards [hzero] with z hzb
      exact (mul_eq_zero.mp hzb).resolve_right (transition_pos B ht b z).ne'
    have hf := (lintegral_eq_zero_iff (transition_meas B t a)).mpr ha
    rw [transition_unit B ht] at hf
    exact one_ne_zero hf
  · obtain ⟨M,hM⟩ := bounded_leg B h ht a
    calc
      _ ≤ ∫⁻ z, ENNReal.ofReal M * transition B t b z ∂base :=
        lintegral_mono_ae (hM.mono fun z hz => mul_le_mul_right' hz _)
      _ < ⊤ := by
        rw [lintegral_const_mul _ (transition_meas B t b),transition_unit B ht,mul_one]
        exact ENNReal.ofReal_lt_top

/-- No abstract kernel or Chapman-Kolmogorov law is supplied to this constructor. -/
def explicitKernel (h : Twice B) : Kernel Pose where
  vol := base
  p := transition B
  pos := fun _ ht p z => (transition_pos B ht p z).ne'
  finite := fun _ ht => transition_finite B h ht
  measurable := fun t _ => transition_meas B t
  pairing := fun _ ht => product_mass B h (half_pos ht)

theorem represents_explicit (h : Twice B) : Represents (explicitKernel B h) B := by
  intro T _ _ a x q
  change series B (2*(T/2)) a x (q.1-0,q.2-0) = _
  simp [show 2*(T/2) = T by ring]

theorem smooth_explicit (h : Twice B) : SmoothKernel (explicitKernel B h) where
  C1 := by
    intro t ht p
    let shift := fun z : Pose => (z.1-p.1,z.2.1-p.2.1,z.2.2)
    have hc : ContDiff ℝ 1 shift := by
      rw [show shift = fun z => z - (p.1,p.2.1,0) by
        funext z
        change (z.1-p.1,z.2.1-p.2.1,z.2.2) = (z.1-p.1,z.2.1-p.2.1,z.2.2-0)
        rw [sub_zero]]
      exact contDiff_id.sub contDiff_const
    exact ((h t ht p.2.2).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).comp hc
  periodic := by
    intro t _ p z
    exact series_period B (2*t) p.2.2 z.2.2 _

theorem leg_eq_profile (h : Twice B) (t a : ℝ) :
    leg (explicitKernel B h) t a = profile B t a := by
  funext z
  change (series B (2*t) a z.2.2 (z.1-0,z.2.1-0)).toReal = _
  simp [profile]

end Sew

end Lift
end Vision
end BridgeSpectrum

