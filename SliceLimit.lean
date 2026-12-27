import SliceFormula

/-! Exact angular marginal limit on both moving gates, including every winding. -/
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

open Pair.Rotating
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (B : PinnedGaussian μ)
    {t d : ℝ}

def scaleSlice (t a x b y : ℝ) :=
  ENNReal.ofReal (massUnit t) * pairedSlice B t a x b y

def scaled (t d x : ℝ) := scaleSlice B t 0 x d x
def moveAngle (t v : ℝ) := π/2-t*v

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
  {T a D b r v : ι → ℝ} {α β ρ : ℝ}
variable {w : ι → ℝ} {σ : ℝ}

omit [l.IsCountablyGenerated] in
theorem angle_small (ht : Tendsto T l (𝓝[>] 0)) (hw : Tendsto w l (𝓝 σ)) :
    Tendsto (fun i => T i*w i) l (𝓝 0) := by
  simpa using (tendsto_nhdsWithin_iff.mp ht).1.mul hw

theorem slice_limit (ht : Tendsto T l (𝓝[>] 0)) (ha : Tendsto a l (𝓝 α))
    (hv : Tendsto v l (𝓝 ρ)) (hb : Tendsto b l (𝓝 β)) (hw : Tendsto w l (𝓝 σ))
    (hα : axis α) (hβ : axis β) :
    Tendsto (fun i => scaleSlice B (T i) (a i) (a i + moveAngle (T i) (v i))
      (b i) (b i + T i*w i)) l (𝓝 (ENNReal.ofReal (prK*cosh (π*ρ)))) := by
  obtain ⟨ht',h₀⟩ := tendsto_nhdsWithin_iff.mp ht
  have hr := angle_small ht hw
  have hg := winds_limit B ht ha hv hb hr hα hβ
  have he := ((hv.const_mul π).sub (ht'.mul ((hv.pow 2).add (hw.pow 2)))).rexp
  rw [zero_mul,sub_zero] at he
  have hid : exp (π*ρ)*(prK/2+exp (-π*(2*ρ))*(prK/2)) = prK*cosh (π*ρ) := by
    rw [Real.cosh_eq,mul_add,← mul_assoc _ (exp _),← Real.exp_add,
      show π*ρ+-π*(2*ρ) = -(π*ρ) by ring]
    ring
  have h := ENNReal.tendsto_ofReal (he.mul hg)
  rw [hid] at h
  refine h.congr' ?_
  filter_upwards [h₀,ht'.eventually (gt_mem_nhds zero_lt_one),close_angle (angle_limit ht hv),
    short_near hr] with i hi hu hd hs
  have hp : 0 < T i := hi
  rw [scaleSlice,moveAngle,slice_exact B hp hu.le hd hs]
  rw [show ((π/2)^2-(π/2-T i*v i)^2-(T i*w i)^2)/T i =
    π*v i-T i*(v i^2+w i^2) by field_simp; ring]

theorem first_gate (ht : Tendsto T l (𝓝[>] 0)) (hr : Tendsto r l (𝓝 σ))
    (hv : Tendsto v l (𝓝 ρ)) :
    Tendsto (fun i => scaled B (T i) (moveAngle (T i) (r i)) (moveAngle (T i) (v i))) l
      (𝓝 (ENNReal.ofReal (prK*cosh (π*ρ)))) := by
  refine (slice_limit B ht (tendsto_const_nhds (x := (0:ℝ))) hv (angle_limit ht hr) (hr.sub hv)
    (Or.inl rfl) (Or.inr rfl)).congr' ?_
  filter_upwards with i
  simp only [zero_add,scaled,moveAngle,
    show π/2-T i*r i+T i*(r i-v i) = π/2-T i*v i by ring]

theorem second_gate (ht : Tendsto T l (𝓝[>] 0)) (hr : Tendsto r l (𝓝 σ))
    (hv : Tendsto v l (𝓝 ρ)) :
    Tendsto (fun i => scaled B (T i) (moveAngle (T i) (r i)) (-(T i*(r i+v i)))) l
      (𝓝 (ENNReal.ofReal (prK*cosh (π*ρ)))) := by
  refine (slice_limit B ht (angle_limit ht hr) hv (tendsto_const_nhds (x := (0:ℝ)))
    (hr.add hv).neg (Or.inr rfl) (Or.inl rfl)).congr' ?_
  filter_upwards with i
  simp only [scaled,scaleSlice,moveAngle,zero_add,mul_neg,
    show π/2-T i*r i+(π/2-T i*v i) = -(T i*(r i+v i))+π by ring,slice_period]
  rw [slice_swap]

omit [IsProbabilityMeasure μ] in
theorem scaled_period (t d x : ℝ) : scaled B t d (x+π) = scaled B t d x := by
  simp only [scaled,scaleSlice,pairedSlice,series_period]

end Trial
end Lift
end Vision
end BridgeSpectrum
