import ItoEndpoint
import TwistNoise
import JetAlgebra

/-! A one-dimensional second order mean-value identity along a moving direction. -/
noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal
namespace BridgeSpectrum
namespace Vision
namespace Lift
namespace Sew
namespace SpatialIto

open Pair.Rotating Regularity

def Hess (f : Pose → ℝ) := fderiv ℝ (fderiv ℝ f)

def remainder (f : Pose → ℝ) (z v : Pose) (t : ℝ) :=
  (f (z + √t • v) - f z - √t * fderiv ℝ f z v) / t

variable {f : Pose → ℝ} {t : ℝ}

theorem along (hf : ContDiff ℝ 2 f) (z v : Pose) (ht : 0 < t) :
    ∃ r ∈ Ioo (0:ℝ) (√t), remainder f z v t = Hess f (z + r • v) v v / 2 := by
  let path := fun r : ℝ => z + r • v
  let g := fun r => f (path r) - r * fderiv ℝ f z v
  let d := fun r => fderiv ℝ f (path r) v
  have hp (r : ℝ) : HasDerivAt path v r := by
    simpa [path] using (((hasDerivAt_id' r).smul_const v).const_add z)
  have hd (r : ℝ) : HasDerivAt d (Hess f (path r) v v) r := by
    have h := ((d₂ hf (path r)).hasFDerivAt.comp_hasDerivAt r (hp r)).clm_apply
      (hasDerivAt_const r v)
    simpa [Hess,d,Function.comp_def] using h
  have hg (r : ℝ) : HasDerivAt g (d r - fderiv ℝ f z v) r := by
    have h := ((d₁ hf (path r)).hasFDerivAt.comp_hasDerivAt r (hp r)).sub
      ((hasDerivAt_id' r).mul_const (fderiv ℝ f z v))
    simpa only [one_mul] using h
  have h₁ : Continuous g := continuous_iff_continuousAt.mpr fun r => (hg r).continuousAt
  have h₂ : Continuous d := continuous_iff_continuousAt.mpr fun r => (hd r).continuousAt
  obtain ⟨b,hb,he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope g
    (fun r => d r - fderiv ℝ f z v) (sqrt_pos.mpr ht) h₁.continuousOn (fun r _ => hg r)
    (fun r => r^2) (fun r => 2*r) (by fun_prop)
    (fun r _ => by simpa using (hasDerivAt_id' r).pow 2)
  obtain ⟨r,hr,ha⟩ := exists_hasDerivAt_eq_slope d
    (fun x => Hess f (path x) v v) hb.1 h₂.continuousOn (fun x _ => hd x)
  refine ⟨r,⟨hr.1,hr.2.trans hb.2⟩,?_⟩
  have h0 : d 0 = fderiv ℝ f z v := by simp [d,path]
  have g0 : g 0 = f z := by simp [g,path]
  rw [h0,sub_zero] at ha
  rw [sq_sqrt ht.le,zero_pow (by decide : 2 ≠ 0),sub_zero,g0] at he
  change remainder f z v t = Hess f (path r) v v / 2
  rw [ha]
  have hb' := hb.1
  unfold g path at he
  unfold remainder
  field_simp
  linarith only [he]

theorem hess_cont (hf : ContDiff ℝ 2 f) : Continuous (Hess f) :=
  (hf.fderiv_right (m := 1) (by norm_num)).continuous_fderiv le_rfl

theorem second_limit (hf : ContDiff ℝ 2 f) (z : Pose) {v : ℝ → Pose} {V : Pose}
    (hv : Tendsto v (𝓝[>] 0) (𝓝 V)) :
    Tendsto (fun t => remainder f z (v t) t) (𝓝[>] 0) (𝓝 (Hess f z V V / 2)) := by
  have h (t : ℝ) : ∃ r ∈ Icc (0:ℝ) (√t),
      0 < t → remainder f z (v t) t = Hess f (z+r • v t) (v t) (v t) / 2 := by
    by_cases ht : 0 < t
    · obtain ⟨r,hr,he⟩ := along hf z (v t) ht
      exact ⟨r,⟨hr.1.le,hr.2.le⟩,fun _ => he⟩
    exact ⟨0,⟨le_rfl,sqrt_nonneg _⟩,fun h => (ht h).elim⟩
  choose r hr he using h
  have hs : Tendsto (fun t : ℝ => √t) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_sqrt.continuousWithinAt (x := (0:ℝ)) (s := Ioi 0)).tendsto
  have ht := squeeze_zero (fun t => (hr t).1) (fun t => (hr t).2) hs
  have hx : Tendsto (fun t => z + r t • v t) (𝓝[>] 0) (𝓝 z) := by
    simpa using (ht.smul hv).const_add z
  have hh : Continuous (fun p : Pose × Pose => Hess f p.1 p.2 p.2 / 2) :=
    ((((hess_cont hf).comp continuous_fst).clm_apply continuous_snd).clm_apply
      continuous_snd).div_const _
  refine ((hh.tendsto (z,V)).comp (hx.prodMk_nhds hv)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t h
  exact (he t h).symm

end SpatialIto
end Sew
end Lift
end Vision
end BridgeSpectrum
