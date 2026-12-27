import BridgeIdent
import RawLimit

/-! Exact two-leg formula at common spatial endpoints, with no differentiability or semigroup hypothesis. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
open Pair.Rotating

namespace Sew
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (B : PinnedGaussian μ) [IsProbabilityMeasure μ]

theorem prefactor_eq (T l : ℝ) : prefactor T l = kernel1 (2*T) l := by
  unfold kernel1 prefactor gaussian
  rw [show π*(2*T)=2*π*T by ring,div_eq_inv_mul (exp _)]

omit [IsProbabilityMeasure μ] in
theorem at_center (T l : ℝ) (ω : Ω) :
    plane B (2*T) 0 l (0,0) ω = ENNReal.ofReal (score (liftPath T l (B.path ω))/T) := by
  have h : angle (2*T/2) 0 l (B.path ω) = liftPath T l (B.path ω) := by
    funext x; rw [show 2*T/2=T by ring,angle,liftPath,zero_add]
  simp only [plane,spatial,matrix,h,quadratic,score,mul_zero,zero_pow,ne_eq,
    OfNat.ofNat_ne_zero,not_false_eq_true,add_zero,neg_zero,zero_div,exp_zero,
    ENNReal.ofReal_one,mul_one]
  rw [div_div]
  congr 2
  ring

theorem full_term (hB : BridgeLaw B) {T : ℝ} (ht : 0 < T) (d : ℝ) (j : ℤ) :
    (∫⁻ x, density B T d univ j x) = single B (2*T) 0 (winding d j) (0,0) := by
  rw [glue_sector B ht d MeasurableSet.univ j,prefactor_eq,single,
    ← joined_average B hB,averaged]
  congr 1
  apply lintegral_congr
  intro z
  rw [at_center,contribution,indicator_of_mem (mem_univ _)]
  rfl

/-- The two legs meet at an arbitrary midpoint. The spatial coordinates
of the two external endpoints coincide, and d is unrestricted. -/
theorem two_leg (hB : BridgeLaw B) {T : ℝ} (ht : 0 < T) (d : ℝ) :
    paired B T d univ = transition B T origin (target d) := by
  have he : angularSet univ = univ := rfl
  rw [← he,pair_unroll B ht d MeasurableSet.univ (fun _ => iff_of_true trivial trivial)]
  simp only [full_term B hB ht,transition,origin,target,series,sub_zero]

theorem convolution_center (hB : BridgeLaw B) {T : ℝ} (ht : 0 < T) (d : ℝ) :
    (∫⁻ z, transition B (T/2) origin z * transition B (T/2) (target d) z ∂base) =
      transition B T origin (target d) := by
  have h := two_leg B hB ht d
  rw [paired,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ] at h
  exact h

theorem exact_law (hB : BridgeLaw B) {T : ℝ} (ht : 0 < T) (d : ℝ) :
    law B T d = (transition B T origin (target d))⁻¹ •
      base.withDensity (fun z => transition B (T/2) origin z * transition B (T/2) (target d) z) := by
  rw [law,two_leg B hB ht d]
  rfl

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {T r : ι → ℝ} {ρ : ℝ}

/-- The small-time endpoint coefficient, with all winding numbers and the full
transition density in the denominator. Only a genuine pinned law is needed. -/
theorem heat_limit (hB : BridgeLaw B)
    (ht : Tendsto T l (𝓝[>] 0)) (hr : Tendsto r l (𝓝 ρ)) :
    Tendsto (fun i =>
      let d := π/2-T i*r i
      massScale (T i) d * (transition B (T i) origin (target d)).toReal)
      l (𝓝 ((1+exp (-π*ρ))*Pair.prW)) := by
  apply (raw_limits B ht hr).2.1.congr'
  filter_upwards [(tendsto_nhdsWithin_iff.mp ht).2] with i hi
  simp only [measureReal_def,two_leg B hB hi]

end Sew

end Lift
end Vision
end BridgeSpectrum

