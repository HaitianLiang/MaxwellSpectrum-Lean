import FlowContinuity

/-! The horizontal and planar Fisher energies and entropy are continuous up to both endpoints. -/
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

open Radial
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (B : PinnedGaussian μ)
    [IsProbabilityMeasure μ] {t u : ℝ} (d : ℝ)

theorem even_shift {k : Pose → ℝ} {n : ℤ} (hk : ContDiff ℝ 2 k) (hk' : ∀ z, 0 < k z)
    (hp : ∀ z, k (shifted n z) = k z) (y : Pose) :
    gamma (logData k (shifted n y)) = gamma (logData k y) ∧
    extra (logData k (shifted n y)) = extra (logData k y) := by
  have he := shift_deriv (d₁ (hk.log fun z => (hk' z).ne'))
    (n := n) (fun z => congrArg Real.log (hp z)) y
  have hx : direction 0 (shifted n y) = (-1:ℝ)^n • direction 0 y := by
    ext <;> simp [direction,shifted,cos_add_int_mul_pi,sin_add_int_mul_pi]
  have hy : Y (shifted n y) = (-1:ℝ)^n • Y y := by
    ext <;> simp [Y,shifted,cos_add_int_mul_pi,sin_add_int_mul_pi]
  have hv : direction 1 (shifted n y) = direction 1 y := rfl
  have hs : ((-1:ℝ)^n)^2=1 := by rw [← sq_abs,← Real.norm_eq_abs,norm_zpow]; simp
  simp only [gamma,extra,logData,he,hx,hy,hv,map_smul,smul_eq_mul,mul_pow,hs,one_mul,and_self]

theorem left_time (ht : 0 < t) (hu : u ∈ Icc 0 (t/4)) : 0 < t-2*u :=
  by linarith [hu.2]

theorem leg_joint (hB : BridgeLaw B) (ht : 0 < t) (hu : u ∈ Icc 0 (t/4)) (z : Pose) :
    ContinuousAt (Function.uncurry (legAt B t d)) (u,z) :=
  profile_joint B hB (left_time ht hu) d
    (show ContinuousAt (fun x : ℝ × Pose => t-2*x.1) (u,z) by fun_prop) continuousAt_snd

theorem diff_joint (hB : BridgeLaw B) (ht : 0 < t) (hu : u ∈ Icc 0 (t/4)) (z : Pose)
    {v : Pose → Pose} (hv : Continuous v) (hv' : ∀ y, ‖v y‖ ≤ 1) :
    ContinuousAt (fun x : ℝ × Pose =>
      fderiv ℝ (fun y => log (legAt B t d x.1 y)) x.2 (v x.2)) (u,z) := by
  have hd := gradient_joint B hB (left_time ht hu) d
    (show ContinuousAt (fun x : ℝ × Pose => t-2*x.1) (u,z) by fun_prop)
    continuousAt_snd hv hv'
  have h₁ : ContinuousAt (fun x : ℝ × Pose => legAt B t d x.1 x.2) (u,z) := leg_joint B d hB ht hu z
  have hp : 0 < legAt B t d u z := positive_profile B hB (left_time ht hu) d z
  have he : (fun x : ℝ × Pose => (legAt B t d x.1 x.2)⁻¹ *
      fderiv ℝ (legAt B t d x.1) x.2 (v x.2)) =ᶠ[𝓝 (u,z)]
      (fun x => fderiv ℝ (fun y => log (legAt B t d x.1 y)) x.2 (v x.2)) := by
    have ha : ContinuousAt (fun x : ℝ × Pose => t-2*x.1) (u,z) := by fun_prop
    filter_upwards [ha.eventually (lt_mem_nhds (left_time ht hu))] with x hx
    have hq : 0 < legAt B t d x.1 x.2 := positive_profile B hB hx d x.2
    have hf : ContDiff ℝ 2 (legAt B t d x.1) := twice_of_bridge B hB _ hx d
    change _ = fderiv ℝ (log ∘ legAt B t d x.1) x.2 (v x.2)
    rw [((Real.hasDerivAt_log hq.ne').comp_hasFDerivAt x.2 (d₁ hf x.2).hasFDerivAt).fderiv]
    rfl
  exact ContinuousAt.congr (ContinuousAt.mul (h₁.inv₀ hp.ne') hd) he

theorem energy_joint (hB : BridgeLaw B) (ht : 0 < t) (hu : u ∈ Icc 0 (t/4)) (z : Pose)
    {g : Derivatives → ℝ} (hg : g = gamma ∨ g = extra) :
    ContinuousAt (Function.uncurry (fun r => integrand B t d r g)) (u,z) := by
  have h := leg_joint B d hB ht hu z
  have hx := diff_joint B d hB ht hu z (c_direction 0).continuous (fun x => (unit_frame x).1)
  rcases hg with rfl|rfl
  · have hv := diff_joint B d hB ht hu z (c_direction 1).continuous (fun x => (unit_frame x).2.1)
    exact h.mul ((hx.pow 2).add (hv.pow 2))
  · have hy := diff_joint B d hB ht hu z (v := Y) (by unfold Y; fun_prop)
      (fun x => (unit_frame x).2.2)
    exact h.mul ((hx.pow 2).add (hy.pow 2))

theorem energy_cont (hB : BridgeLaw B) (ht : 0 < t) (z : Pose)
    {g : Derivatives → ℝ} (hg : g = gamma ∨ g = extra) :
    ContinuousOn (average B t d z g) (Icc 0 (t/4)) := by
  obtain ⟨L,hL,h⟩ := global_obs B hB (half_pos ht) t d
  refine expect_cont B z (f := fun r => integrand B t d r g) hB (fun r hr => hr.1) hL.le
    ?_ ?_ (fun r hr y => energy_joint B d hB ht hr y hg)
  · intro r hr y
    exact h _ ⟨by linarith [hr.2],by linarith [hr.1]⟩ g (by
      rcases hg with rfl|rfl <;> simp [observables]) y
  · intro r hr n y
    have hp := left_time ht hr
    have hs : ∀ w, legAt B t d r (shifted n w) = legAt B t d r w := shift_profile B _ _ _
    have he := even_shift (twice_of_bridge B hB _ hp d) (positive_profile B hB hp d) hs y
    rcases hg with rfl|rfl <;> simp only [integrand,legAt,shift_profile,he.1,he.2]

theorem entropy_cont (hB : BridgeLaw B) (ht : 0 < t) (z : Pose) :
    ContinuousOn (entropy B t d z) (Icc 0 (t/4)) := by
  obtain ⟨L,hL,h⟩ := global_jet B hB (half_pos ht) t d
  refine expect_cont B z (f := fun r y => legAt B t d r y * log (legAt B t d r y)) hB
    (fun r hr => hr.1) (M := 1+L^2) (by positivity) ?_ ?_ ?_
  · intro r hr y
    let v := legAt B t d r y
    have hp : 0 < v := positive_profile B hB (left_time ht hr) d y
    have hu : v ≤ L := (le_abs_self _).trans
      (h (t-2*r) ⟨by linarith [hr.2],by linarith [hr.1]⟩ y).val
    change ‖v * log v‖ ≤ _
    rw [Real.norm_eq_abs,abs_le]
    constructor
    · have hl := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.mpr hp)) hp.le
      rw [Real.log_inv,mul_sub,mul_inv_cancel₀ hp.ne'] at hl
      nlinarith [sq_nonneg L]
    · nlinarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hp) hp.le,
        pow_le_pow_left₀ hp.le hu 2]
  · intro r hr n y
    simp only [legAt,shift_profile]
  · intro r hr y
    have hc := leg_joint B d hB ht hr y
    have hp : 0 < legAt B t d r y := positive_profile B hB (left_time ht hr) d y
    exact hc.mul (hc.log hp.ne')

end Regularity
end Sew
end Lift
end Vision
end BridgeSpectrum
