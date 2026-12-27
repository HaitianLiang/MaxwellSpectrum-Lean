import SharpRay

/-! One-sided sharp spectral asymptotics with no local or conductance hypothesis. -/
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

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {ρ : ℝ}

theorem graph_limit {K : Kernel Pose} {B : Noise μ} (D : Disintegration K B) (p : ι → Parameters K)
    (ht : Tendsto (fun i => (p i).T) l (𝓝[>] 0))
    (hr : Tendsto (fun i => (p i).tilt) l (𝓝 ρ)) :
    Tendsto (fun i => magnify (p i).T * (p i).data.graphRate) l (𝓝 (prC*cosh (π*ρ/2))) := by
  obtain ⟨hp,hm⟩ := both_masses D p ht hr
  let q := fun i => (p i).data
  have he : ∀ᶠ i in l, (q i).d = π/2-(q i).T*(p i).tilt ∧
      (q i).e = π/2+(q i).T*(p i).tilt := Eventually.of_forall fun _ => ⟨rfl,rfl⟩
  obtain ⟨h₁,h₂,h₃⟩ := Rotating.limits (p := q) ht hr he
    (Eventually.of_forall fun i => (p i).coefficient_identity)
  have hw := (profile_limit (p := q) ht hr he h₃ h₁ h₂).mul (graph_asymptotic (p := q) hp hm)
  rw [mul_one] at hw
  refine hw.congr' (Eventually.of_forall fun i => ?_)
  rw [mul_assoc,mul_div_cancel₀ _ (q i).sharp_pos.ne']
  rfl

theorem wiener_limsup [l.NeBot] (A : Wiener μ) {T r : ι → ℝ}
    (ht : Tendsto T l (𝓝[>] 0)) (hr : Tendsto r l (𝓝 ρ)) :
    let B := pinned A
    let h := twice_wiener A
    let K := explicitKernel B h
    ∃ p : ι → Parameters K,
    (∀ᶠ i in l, (p i).T = T i ∧ (p i).tilt = r i ∧
      (p i).law = law B (T i) (π/2-T i*r i)) ∧
    let F := fun i => frame rfl (smooth_explicit B h) (p i)
    let gapT := fun i => gap (F i).evaluation (F i).derivative
    let L := 16*√(2*(π^2-4)/(π*(3*π^2-4))) * Real.cosh (π*ρ/2)
    (∃ U : ι → ℝ, Tendsto U l (𝓝 L) ∧
      ∀ᶠ i in l, 0 ≤ gapT i ∧ T i ^ ((3:ℝ)/2)*exp (π^2/(8*T i))*gapT i ≤ U i) ∧
    limsup (fun i => T i ^ ((3:ℝ)/2)*exp (π^2/(8*T i))*gapT i) l ≤ L := by
  let B := pinned A
  let h := twice_wiener A
  let K := explicitKernel B h
  have hvol : K.vol = (volume : Measure Pose).restrict fundamental := rfl
  obtain ⟨p,hp⟩ := parameters hvol ht hr
  have ht' : Tendsto (fun i => (p i).T) l (𝓝[>] 0) := ht.congr' (hp.mono fun _ h => h.1.symm)
  have hr' : Tendsto (fun i => (p i).tilt) l (𝓝 ρ) := hr.congr' (hp.mono fun _ h => h.2.symm)
  have D := disintegration B hvol (represents_explicit B h)
  obtain ⟨δ,hδ,hU⟩ := wiener_sharp_upper A ht hr
  have he := (error_limit D p ht' hr').pow 2
  rw [zero_pow (by norm_num : (2:ℕ) ≠ 0)] at he
  have hq := (hδ.const_add 1).div (he.const_sub 1) (by norm_num)
  rw [add_zero,sub_zero,div_one] at hq
  have hx := (graph_limit D p ht' hr').mul hq
  rw [mul_one] at hx
  let U := fun i => magnify (p i).T * (p i).data.graphRate * ((1+δ i)/(1-scaleError (p i)^2))
  let F := fun i => frame hvol (smooth_explicit B h) (p i)
  let g := fun i => gap (F i).evaluation (F i).derivative
  have hu : ∀ᶠ i in l, 0 ≤ g i ∧ magnify (T i)*g i ≤ U i := by
    filter_upwards [hp,hU,he.eventually (gt_mem_nhds zero_lt_one)] with i hi hu he'
    obtain ⟨hl,hg⟩ := sharp_ray (p i) hu.1 he' (hu.2 (p i) hi.1 hi.2)
    refine ⟨hl,?_⟩
    have hm : 0 ≤ magnify (p i).T := by have := (p i).time; unfold magnify; positivity
    rw [← hi.1]
    exact (mul_le_mul_of_nonneg_left hg hm).trans_eq (mul_assoc _ _ _).symm
  have hb : l.IsBoundedUnder (· ≥ ·) (fun i => magnify (T i)*g i) := by
    refine ⟨0,?_⟩
    change ∀ᶠ i in l, 0 ≤ magnify (T i)*g i
    filter_upwards [hp,hu] with i hi hgi
    have ht0 : 0 < T i := hi.1 ▸ (p i).time
    exact mul_nonneg (by unfold magnify; positivity) hgi.1
  refine ⟨p,?_,⟨U,hx,hu⟩,?_⟩
  · filter_upwards [hp] with i hi
    refine ⟨hi.1,hi.2,?_⟩
    rw [frame_law A (twice_wiener A),Parameters.angle,hi.1,hi.2]
  · exact (limsup_le_limsup (hu.mono fun _ hi => hi.2) hb.isCoboundedUnder_le
      hx.isBoundedUnder_le).trans_eq hx.limsup_eq

end Trial
end Lift
end Vision
end BridgeSpectrum
