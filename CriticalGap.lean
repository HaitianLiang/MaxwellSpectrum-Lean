import CriticalScale

/-! A critical-scale Rayleigh upper bound for the actual Wiener midpoint form. -/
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

theorem scaled_ray {t g v N M L D : ℝ} (ht : 0 < t) (hv : 0 < v) (hN : 0 < N)
    (hg : g ≤ 4*(D/t)^2*M/v) (hm : M*N*barrier t ≤ L*√t) :
    t ^ ((3:ℝ)/2) * barrier t * g ≤ 4*D^2*L/(N*v) := by
  have hb : 0 < barrier t := exp_pos _
  have hs := Real.sqrt_pos.mpr ht
  rw [power_eq ht]
  calc
    _ ≤ t * √t * barrier t * (4*(D/t)^2*M/v) := mul_le_mul_of_nonneg_left hg (by positivity)
    _ = (4*D^2/(N*v*√t)) * (M*N*barrier t) := by
      field_simp
      ring_nf
      rw [sq_sqrt ht.le]; ring
    _ ≤ (4*D^2/(N*v*√t)) * (L*√t) := mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by field_simp; ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (B : PinnedGaussian μ) {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {ρ : ℝ}
    {h : Twice B} (p : ι → Parameters (explicitKernel B h))

omit [l.IsCountablyGenerated] in
theorem layer_order (hB : BridgeLaw B)
    (ht : Tendsto (fun i => (p i).T) l (𝓝[>] 0)) (hr : Tendsto (fun i => (p i).tilt) l (𝓝 ρ)) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ i in l,
      (p i).law.real (thin (p i).T) * centerMass B (p i).T (p i).tilt * barrier (p i).T ≤
        L * √(p i).T := by
  let R := |ρ|+1
  obtain ⟨C,hC,hc⟩ := uniform_center B hB (S := Icc (-(2*(1+R))) (2*(1+R))) isCompact_Icc
  obtain ⟨ht₁,ht₂⟩ := tendsto_nhdsWithin_iff.mp ht
  have hf : Tendsto (fun i => (p i).T/2) l (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using ht₁.div_const 2,
      Eventually.of_forall fun i => half_pos (p i).time⟩
  refine ⟨layerCost C,layerCost_pos hC,?_⟩
  filter_upwards [ht₁.eventually (gt_mem_nhds zero_lt_one),hr.abs.eventually
    (gt_mem_nhds (lt_add_one |ρ|)),hf.eventually hc] with i hu hi hk
  exact layer_scale B (p i) hB hu.le hi.le hC hk

theorem critical_upper (hB : BridgeLaw B)
    (ht : Tendsto (fun i => (p i).T) l (𝓝[>] 0)) (hr : Tendsto (fun i => (p i).tilt) l (𝓝 ρ)) :
    let A := fun i => frame rfl (smooth_explicit B h) (p i)
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l,
      0 ≤ gap (A i).evaluation (A i).derivative ∧
      (p i).T ^ ((3:ℝ)/2) * barrier (p i).T * gap (A i).evaluation (A i).derivative ≤ C := by
  have D := disintegration B (K := explicitKernel B h) rfl (represents_explicit B h)
  obtain ⟨_,hm,hn⟩ := occupation D ht hr
  obtain ⟨L,hL,hl⟩ := layer_order B p hB ht hr
  obtain ⟨C,_,htrial⟩ := trial rfl (smooth_explicit B h)
  have he := (error_limit D p ht hr).pow 2
  rw [zero_pow (by norm_num : (2:ℕ) ≠ 0)] at he
  let V := 1/(1+exp (-π*ρ)) * (exp (-π*ρ)/(1+exp (-π*ρ)))
  have hv : Tendsto (fun i => Pair.variance (p i).data.m (p i).data.n) l (𝓝 V) := by
    apply (hm.mul hn).congr'
    exact Eventually.of_forall fun i => by dsimp only [Pair.variance]; rw [mass_sum,div_one]
  have hk := center_limit B hB ht hr
  have hV : 0 < V := by unfold V; positivity
  have hK := center_pos ρ
  let U := 4*C^2*L/(centerLimit ρ * V)
  have hu : 0 ≤ U := by unfold U; positivity
  have ha := (tendsto_const_nhds (x := 4*C^2*L) (f := l)).div (hk.mul hv) (by positivity)
  refine ⟨U+1,by positivity,?_⟩
  filter_upwards [he.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)),
    close_angle (angle_limit ht hr),hl,hk.eventually (lt_mem_nhds hK),
    (tendsto_nhdsWithin_iff.mp ht).1.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    ha.eventually (gt_mem_nhds (lt_add_one U))] with i hi hd hmass hpos ht' hb
  obtain ⟨u,hf,hu'⟩ := htrial (p i) (hd.trans (by norm_num)) _ (p i).time ht'.le
  have hg := ray_thin (p i) (u := u) hf hi.le (sq_nonneg _) hu'
  exact ⟨hg.1,(scaled_ray (p i).time (var_pos (p i)) hpos hg.2 hmass).trans hb.le⟩

/-- Upper estimate at the critical exponential rate with the power T^(-3/2).
No gradient estimate, local Poincaré bound or capacity hypothesis is required. -/
theorem wiener_critical_upper [l.NeBot] (A : Wiener μ) {T r : ι → ℝ}
    (ht : Tendsto T l (𝓝[>] 0)) (hr : Tendsto r l (𝓝 ρ)) :
    let B := pinned A
    let K := explicitKernel B (twice_wiener A)
    ∃ p : ι → Parameters K,
    (∀ᶠ i in l, (p i).T = T i ∧ (p i).tilt = r i ∧
      (p i).law = law B (T i) (π/2-T i*r i)) ∧
    let F := fun i => frame rfl (smooth_explicit B (twice_wiener A)) (p i)
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l,
      0 ≤ gap (F i).evaluation (F i).derivative ∧
      T i ^ ((3:ℝ)/2) * exp (π^2/(8*T i)) * gap (F i).evaluation (F i).derivative ≤ C := by
  let B := pinned A
  let K := explicitKernel B (twice_wiener A)
  have hvol : K.vol = (volume : Measure Pose).restrict fundamental := rfl
  obtain ⟨p,hp⟩ := parameters hvol ht hr
  have ht' : Tendsto (fun i => (p i).T) l (𝓝[>] 0) := ht.congr' (hp.mono fun _ h => h.1.symm)
  have hr' : Tendsto (fun i => (p i).tilt) l (𝓝 ρ) := hr.congr' (hp.mono fun _ h => h.2.symm)
  obtain ⟨C,hc,hg⟩ := critical_upper B p (pinned_law A) ht' hr'
  refine ⟨p,?_,C,hc,?_⟩
  · filter_upwards [hp] with i hi
    refine ⟨hi.1,hi.2,?_⟩
    rw [frame_law A (twice_wiener A),Parameters.angle,hi.1,hi.2]
  · filter_upwards [hp,hg] with i hi hg'
    rw [← hi.1]
    exact hg'

end Trial
end Lift
end Vision
end BridgeSpectrum
