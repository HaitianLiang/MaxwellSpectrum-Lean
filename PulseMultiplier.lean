import PulseDifferentiate

/-! Spatial multiplier for radial integration. The gain in the change of density controls the undamped mass. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


open scoped ContDiff

def pulseDiv (f : Full n → ℝ) (z : Full n) := (f z)^2 / pulseSize z.2

theorem pulse_div_test (hn : 3 ≤ n) {f : Full n → ℝ} (hf : testClass f) :
    testClass (pulseDiv f) := by
  obtain ⟨R,hR,hr⟩ := hf.2
  have hh : ContDiff ℝ ∞ (fun z : Cover n => pulseSize z.2) := by
    unfold pulseSize spatialSq pointSq
    refine contDiff_const.add (ContDiff.sum fun i _ => ?_)
    have h : ContDiff ℝ ∞ (fun z : Cover n => z.2 i) :=
      (contDiff_apply ℝ Point i).comp contDiff_snd
    exact ((contDiff_fst.comp h).pow 2).add ((contDiff_snd.comp h).pow 2)
  refine ⟨(hf.1.pow 2).div hh (fun x => (zero_lt_one.trans_le (pulseSize_ge hn x.2)).ne'),
    R,hR,fun z hz => ?_⟩
  simp [pulseDiv,hr z hz]

theorem pulse_sq_test {f : Full n → ℝ} (hf : testClass f) :
    testClass (fun z => f z ^ 2) := by
  obtain ⟨R,hR,hr⟩ := hf.2
  exact ⟨hf.1.pow 2,R,hR,fun z hz => by simp [hr z hz]⟩

theorem pulse_shrink_test {f : Full n → ℝ} (hf : testClass f) {a : ℝ} (ha : 0 < a) :
    testClass (fun z => f (shrinkPoint a z)) := by
  obtain ⟨R,hR,hr⟩ := hf.2
  refine ⟨hf.1.comp (show ContDiff ℝ ∞ (pulseRay (n := n) a) from
    contDiff_fst.prodMk (contDiff_const.smul contDiff_snd)),
    R/a,by positivity,fun z hz => hr _ ?_⟩
  change R ≤ ‖a • z.2‖
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha,mul_comm]
  exact (div_le_iff₀ ha).mp hz

theorem pulse_size_scale (a : ℝ) (q : Space n) :
    spatialSq (a • q) = a^2 * spatialSq q := by
  unfold spatialSq
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp [pointSq]
  ring

theorem pulse_div_nn (hn : 3 ≤ n) (f : Full n → ℝ) (z : Full n) :
    0 ≤ pulseDiv f z :=
  div_nonneg (sq_nonneg _) (zero_le_one.trans (pulseSize_ge hn _))

theorem pulse_gain_point (hn : 3 ≤ n) {T a : ℝ} (ht : 0 < T) (ha : 0 < a) (hu : a ≤ 1)
    {f : Full n → ℝ} (hz : pulseExteriorTest f) (z : Full n) :
    ENNReal.ofReal (pulseDiv f (shrinkPoint a z) + ((1-a)/T)*(f (shrinkPoint a z))^2) ≤
      tiltSpace (T/2) a z.2 ^ 2 * ENNReal.ofReal (pulseDiv f (shrinkPoint a z)) := by
  let w := shrinkPoint a z
  let r := spatialSq z.2
  have h₀ : 0 ≤ r := (sq_nonneg _).trans (spatial_sq_bound hn _)
  by_cases hx : ‖w.2‖ < 1
  · have hh : f (shrinkPoint a z) = 0 := hz _ hx
    simp [pulseDiv,hh]
  have h₁ : 1 ≤ spatialSq w.2 := by nlinarith [spatial_sq_bound hn w.2]
  have h₂ : spatialSq w.2 ≤ r := by
    change spatialSq (a • z.2) ≤ r
    rw [pulse_size_scale]
    exact mul_le_of_le_one_left h₀ (pow_le_one₀ ha.le hu)
  have h₃ : pulseSize w.2 ≤ 2*r := by unfold pulseSize; linarith
  have h₄ : (1-a)*pulseSize w.2 ≤ 2*((1-a^2)*r) := by
    have hl : (1-a) ≤ 1-a^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr hu),mul_le_mul_of_nonneg_right hl h₀]
  rw [tiltSpace,← ENNReal.ofReal_pow (exp_pos _).le,← ENNReal.ofReal_mul (by positivity),sq (exp _),
    ← exp_add,← add_div,mul_div_cancel₀ T (by norm_num : (2:ℝ) ≠ 0)]
  apply ENNReal.ofReal_le_ofReal
  have hp : 0 < pulseSize w.2 := zero_lt_one.trans_le (pulseSize_ge hn _)
  have he : (f w)^2 = pulseSize w.2 * pulseDiv f w := (mul_div_cancel₀ _ hp.ne').symm
  change pulseDiv f w + (1-a)/T * (f w)^2 ≤ exp (((1-a^2)*r + (1-a^2)*r)/T) * pulseDiv f w
  rw [he,← mul_assoc,div_mul_eq_mul_div,← one_add_mul]
  exact mul_le_mul_of_nonneg_right ((show 1+(1-a)*pulseSize w.2/T ≤
      ((1-a^2)*r + (1-a^2)*r)/T+1 by
        rw [add_comm]; exact add_le_add (div_le_div_of_nonneg_right (by linarith) ht.le) le_rfl).trans
    (add_one_le_exp _)) (pulse_div_nn hn f w)

end Roots
end MaxwellNetwork
