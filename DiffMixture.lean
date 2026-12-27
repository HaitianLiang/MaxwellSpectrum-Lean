import DiffPin

/-! The averaged spatial density for every prescribed angular displacement. Its normalization does not use a null-set choice. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


open Pair.Rotating

def pinWeight (hn : 3 ≤ n) (t : ℝ) (y d : Coord n) (w : Drivers n) (q : Space n) :=
  spatialProduct (2*t) (pinnedBlocks hn t y d w) q

def profile (hn : 3 ≤ n) (t : ℝ) (y d : Coord n) (q : Space n) :=
  ∫⁻ w, pinWeight hn t y d w q ∂batch n

theorem weight_meas {X : Type*} [MeasurableSpace X] (hn : 3 ≤ n) (t : ℝ) (y : Coord n)
    {d : X → Coord n} {w : X → Drivers n} {q : X → Space n}
    (hd : Measurable d) (hw : Measurable w) (hq : Measurable q) :
    Measurable (fun x => pinWeight hn t y (d x) (w x) (q x)) := by
  unfold pinWeight spatialProduct
  refine Finset.measurable_prod _ fun i _ => ?_
  have hm := matrix_measurable (pinned (angularDriver hn i)) (speed n t) (2*π*y i)
    ((measurable_const (a := 2*π)).mul ((measurable_pi_apply i).comp hd)) hw
  exact hm.spatialM (2*t) ((measurable_pi_apply i).comp hq)

theorem profile_meas {X : Type*} [MeasurableSpace X] (hn : 3 ≤ n) (t : ℝ) (y : Coord n)
    {d : X → Coord n} {q : X → Space n} (hd : Measurable d) (hq : Measurable q) :
    Measurable (fun x => profile hn t y (d x) (q x)) :=
  (weight_meas hn t y (hd.comp measurable_fst) measurable_snd
    (hq.comp measurable_fst)).lintegral_prod_right'

theorem mixture (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t) (y d : Coord n)
    {f : Space n → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ w, ∫⁻ q, f q ∂Measure.pi (fun i => planar (2*t) (pinnedBlocks hn t y d w i))
        ∂batch n) = ∫⁻ q, profile hn t y d q * f q := by
  have h : Measurable (fun z : Drivers n × Space n =>
      pinWeight hn t y d z.1 z.2 * f z.2) :=
    (weight_meas hn t y measurable_const measurable_fst measurable_snd).mul (hf.comp measurable_snd)
  calc
    _ = ∫⁻ w, ∫⁻ q, pinWeight hn t y d w q * f q ∂volume ∂batch n := by
      apply lintegral_congr_ae
      filter_upwards [pinned_good hn ht y d] with w hw
      rw [full_density (by positivity : 0 < 2*t) hw]
      exact lintegral_withDensity_eq_lintegral_mul _ (spatialProduct_meas _ _) hf
    _ = ∫⁻ q, ∫⁻ w, pinWeight hn t y d w q * f q ∂batch n ∂volume :=
      lintegral_lintegral_swap (f := fun w q => pinWeight hn t y d w q * f q) h.aemeasurable
    _ = _ := lintegral_congr fun q =>
      lintegral_mul_const _ (weight_meas hn t y measurable_const measurable_id measurable_const)

theorem profile_unit (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t) (y d : Coord n) :
    (∫⁻ q, profile hn t y d q) = 1 := by
  have h := mixture hn ht y d (measurable_const (a := (1:ℝ≥0∞)))
  simp only [mul_one] at h
  rw [← h]
  calc
    _ = ∫⁻ _w, (1:ℝ≥0∞) ∂batch n := by
      apply lintegral_congr_ae
      filter_upwards [pinned_good hn ht y d] with w hw
      haveI : ∀ i, IsProbabilityMeasure (planar (2*t) (pinnedBlocks hn t y d w i)) :=
        fun i => planar_prob (by positivity) (hw i)
      simp
    _ = _ := by simp

end Roots
end MaxwellNetwork
