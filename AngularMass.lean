import WindingSum

/-! Raw angular density of the conditioned Gaussian mixture. Relative Laplace estimates without a spatial kernel. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
open Pair.Rotating

def gaussian (T x : ℝ) := exp (-(x^2)/(2*T))
def chosen (d : ℝ) (b : Bool) := if b then d else d-π

theorem switch {T : ℝ} (ht : 0 < T) (r : ℝ) :
    gaussian T (π/2-T*r-π) = gaussian T (π/2-T*r)*exp (-π*r) := by
  unfold gaussian
  rw [← exp_add]
  congr 1
  field_simp; ring

namespace Noise
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (B : Noise μ)

def raw (T d : ℝ) (S : Set ℝ) := ∑' j : ℤ, gaussian T (winding d j) * B.average T d j S

omit [IsProbabilityMeasure μ] in
theorem rescale (T d : ℝ) (b : Bool) :
    B.raw T d (sector d b) = gaussian T d * B.scaled T d b := by
  rw [raw,scaled,← tsum_mul_left]
  apply tsum_congr
  intro j
  unfold term gaussian
  rw [← mul_assoc,← exp_add]
  congr 2
  unfold cost; ring

variable {ι : Type*} {l : Filter ι} {T r : ι → ℝ} {ρ : ℝ}

theorem sum_exists (ht : Tendsto T l (𝓝[>] 0)) (hr : Tendsto r l (𝓝 ρ)) (b : Bool) :
    ∀ᶠ i in l, let d := π/2-T i*r i; Summable (fun j => gaussian (T i) (winding d j)*B.average (T i) d j (sector d b)) := by
  filter_upwards [B.summable_terms ht hr b] with i hi
  let d := π/2-T i*r i
  apply (hi.mul_left (gaussian (T i) d)).congr
  intro j
  change gaussian _ d * (exp (cost (T i) d j) * B.average (T i) d j (sector d b)) =
    gaussian _ (winding d j) * B.average (T i) d j (sector d b)
  unfold gaussian
  rw [← mul_assoc,← exp_add]
  congr 2
  unfold cost; ring

/-- Relative mass of either angular sector, including all winding numbers. -/
theorem relative_mass [l.IsCountablyGenerated] (ht : Tendsto T l (𝓝[>] 0))
    (hr : Tendsto r l (𝓝 ρ)) (b : Bool) :
    Tendsto (fun i =>
      let d := π/2-T i*r i
      B.raw (T i) d (sector d b) / (well (chosen d b) * gaussian (T i) (chosen d b))) l (𝓝 1) := by
  have hd := angle_limit ht hr
  have hl := B.scaled_limit ht hr b
  have hp := Pair.prW_pos
  cases b
  · have he := hd.sub_const π
    rw [show π/2-π = -(π/2) by ring] at he
    have hv := ((Real.continuous_exp.tendsto _).comp (hr.const_mul (-π))).mul
      (well_limit he (Or.inr rfl))
    simp only [principal,Bool.false_eq_true,if_false] at hl
    have h := hl.div hv (by positivity)
    rw [div_self (by positivity : exp (-π*ρ)*Pair.prW ≠ 0)] at h
    apply h.congr'
    filter_upwards [(tendsto_nhdsWithin_iff.mp ht).2] with i hi
    simp only [chosen,Bool.false_eq_true,if_false,Function.comp_apply,rescale,switch hi]
    rw [show well (π/2-T i*r i-π) * (gaussian (T i) (π/2-T i*r i)*exp (-π*r i)) =
      gaussian (T i) (π/2-T i*r i) * (exp (-π*r i) * well (π/2-T i*r i-π)) by ring,
      mul_div_mul_left _ _ (show gaussian (T i) (π/2-T i*r i) ≠ 0 from (exp_pos _).ne')]
    rfl
  · simp only [principal,if_true] at hl
    have h := hl.div (well_limit hd (Or.inl rfl)) hp.ne'
    rw [div_self hp.ne'] at h
    apply h.congr'
    filter_upwards with i
    simp only [chosen,if_true,rescale]
    rw [mul_comm (well _),mul_div_mul_left _ _ (show gaussian (T i) (π/2-T i*r i) ≠ 0 from (exp_pos _).ne')]
    rfl

end Noise

end Lift
end Vision
end BridgeSpectrum

