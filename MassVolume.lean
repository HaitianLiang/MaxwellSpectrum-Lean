import MassTrace

/-! Cancellation of the singular peak and polynomial lower volume of the tube of paths. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


open Metric

def spatialDim (n : ℕ) := Module.finrank ℝ (Space n)
def patchBase (n : ℕ) (r : ℝ) :=
  (angleLaw n 1).real (ball 0 r) * volume.real (ball (0:Space n) 1)

theorem patch_base_pos {r : ℝ} (hr : 0 < r) : 0 < patchBase n r :=
  mul_pos (ENNReal.toReal_pos (angle_ball_pos zero_lt_one (0:Coord n) (by simp) hr).ne'
    (measure_ne_top _ _)) (ENNReal.toReal_pos
      (isOpen_ball.measure_pos volume ⟨(0:Space n),mem_ball_self zero_lt_one⟩).ne' measure_ball_lt_top.ne)

theorem angle_ball_mono {t r : ℝ} (ht : t ≤ 1) :
    angleLaw n 1 (ball 0 r) ≤ angleLaw n t (ball 0 r) := by
  rw [angleLaw,angleLaw,Measure.map_apply (offset_meas _) measurableSet_ball,
    Measure.map_apply (offset_meas _) measurableSet_ball]
  refine measure_mono fun x hx => ?_
  simp only [Set.mem_preimage,mem_ball,dist_zero_right] at hx ⊢
  have he : offset t x = √t • offset 1 x := by ext i; simp [offset]
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (Real.sqrt_le_one.mpr ht)) hx

theorem patch_volume (hn : 3 ≤ n) {t r : ℝ} (ht : 0 < t) (hs : t ≤ 1) :
    patchBase n r * t^(spatialDim n) ≤ (patchLaw n t r).real Set.univ := by
  haveI : Nonempty (Fin n) := ⟨originIndex hn⟩
  have hv := ENNReal.toReal_mono (measure_ne_top _ _) (angle_ball_mono (n := n) (r := r) hs)
  rw [Measure.real,patch_total,Measure.addHaar_ball volume _ ht.le,
    ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  unfold patchBase spatialDim Measure.real
  rw [mul_assoc,mul_comm _ (t ^ _)]
  exact mul_le_mul_of_nonneg_right hv (by positivity)

def passageBase (n : ℕ) (r : ℝ) :=
  (1/(4*π))^n * exp (-totalExpense n)^2 * patchBase n r

theorem passage_base_pos {r : ℝ} (hr : 0 < r) : 0 < passageBase n r := by
  have h := patch_base_pos (n := n) hr
  unfold passageBase
  positivity

theorem peak_product (n : ℕ) {t : ℝ} (ht : 0 < t) :
    t^n * (prefloor n t).toReal = (1/(4*π))^n := by
  rw [prefloor,ENNReal.toReal_pow,ENNReal.toReal_ofReal
    (show 0 ≤ commonPeak t by unfold commonPeak; positivity),← mul_pow]
  unfold commonPeak
  congr 1
  field_simp
  ring

theorem passage_factor (hn : 3 ≤ n) {T H d : ℝ} (ht : 0 < T) (hs : T/2 ≤ 1) :
    (prefloor n (T/2)).toReal * (passageBase n d * ((T/2)^spatialDim n * exp (-H/T))) ≤
    (channelFactor n T H).toReal * (patchLaw n (T/2) d).real Set.univ := by
  refine le_trans (le_of_eq ?_)
    (mul_le_mul_of_nonneg_left (patch_volume (r := d) hn (half_pos ht) hs) ENNReal.toReal_nonneg)
  simp only [channelFactor,passageBase,cushion,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (half_pos ht).le,ENNReal.toReal_ofReal (exp_pos _).le]
  rw [← peak_product n (half_pos ht)]
  ring

end Roots
end MaxwellNetwork
