import WindCurve

/-! An intrinsic angular gradient on the torus. Its squared norm is computed in the same ray frame as the physical energy. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


def WindSmooth (f : Torus n → ℝ) := ContDiff ℝ 1 (f ∘ project)

theorem windSmooth_meas (hn : 3 ≤ n) {f : Torus n → ℝ} (hf : WindSmooth f) :
    Measurable f := by
  have h : ContDiff ℝ 1 (f ∘ project) := hf
  simpa only [Function.comp_def,rep_spec] using
    h.continuous.measurable.comp (rep_meas (originIndex hn))

def windGradient (hn : 3 ≤ n) (f : Torus n → ℝ) (a : Torus n) (k : Fin n) :=
  fderiv ℝ (f ∘ project) (representative (originIndex hn) a) (ray k)

def windFee (hn : 3 ≤ n) (f : Torus n → ℝ) (a : Torus n) :=
  ENNReal.ofReal (lengthSq (windGradient hn f a))

theorem windGradient_lift (hn : 3 ≤ n) {f : Torus n → ℝ} (hf : WindSmooth f)
    (y : Coord n) (k : Fin n) :
    windGradient hn f (project y) k = fderiv ℝ (f ∘ project) y (ray k) := by
  have h : ContDiff ℝ 1 (f ∘ project) := hf
  have hd (x : Coord n) : deriv (fun s : ℝ => f (project (x + s • ray k))) 0 =
      fderiv ℝ (f ∘ project) x (ray k) := by
    have hu : HasDerivAt (fun s : ℝ => x + s • ray k) (ray k) 0 := by
      simpa using (((hasDerivAt_id' (0:ℝ)).smul_const (ray k)).const_add x)
    simpa only [Function.comp_def,zero_smul,add_zero] using
      ((h.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 hu).deriv
  unfold windGradient
  rw [← hd,← hd]
  congr 1
  funext s
  congr 1
  let i := originIndex hn
  let r : Shift n := ⟨correction i y,correction_sum i y⟩
  change project (y-shift r + s • ray k) = project (y + s • ray k)
  rw [← shift_project (y-shift r + s • ray k) r,show y-shift r + s • ray k + shift r =
    y + s • ray k by abel]

theorem windFee_meas (hn : 3 ≤ n) {f : Torus n → ℝ} (hf : WindSmooth f) :
    Measurable (windFee hn f) := by
  have h : ContDiff ℝ 1 (f ∘ project) := hf
  have hg (k : Fin n) : Measurable (fun a => windGradient hn f a k) :=
    ((h.continuous_fderiv le_rfl).clm_apply (continuous_const (y := ray k))).measurable.comp
      (rep_meas _)
  exact (Finset.measurable_sum _ fun k _ => (hg k).pow_const (2:ℕ)).ennreal_ofReal

theorem wind_work (hn : 3 ≤ n) {f : Torus n → ℝ} (hf : WindSmooth f)
    (x y : Coord n) (hy : ∑ k, y k = 0) :
    ENNReal.ofReal ((fderiv ℝ (f ∘ project) x y)^2) ≤
      ENNReal.ofReal (lengthSq y) * windFee hn f (project x) := by
  have he : fderiv ℝ (f ∘ project) x y = ∑ k, y k * windGradient hn f (project x) k := by
    conv_lhs => rw [← decompose_rays y hy]
    simp only [map_sum,map_smul,smul_eq_mul,windGradient_lift hn hf]
  rw [he,windFee,← ENNReal.ofReal_mul (show 0 ≤ lengthSq y from sum_nonneg fun _ _ => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (sum_mul_sq_le_sq_mul_sq _ _ _)

end Roots
end MaxwellNetwork
