import DiffTrialBound
import ScaledMoments

/-! Spatial integration at fixed angular lift. No independence of the angular coordinates is required. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


open Pair.Rotating Regularity

theorem mid_good_blocks {M N : Sym} (hm : good M) (hn : good N) :
    good (midM M N) := by
  have h := plus_good hm hn
  have hd : (midM M N).det = (plusM M N).det / 4 := by
    simp only [Sym.det,midM,plusM]
    ring
  exact ⟨half_pos h.1,half_pos h.2.1,hd.symm ▸ div_pos h.2.2 (by norm_num)⟩

theorem spatial_even (T : ℝ) (M : Sym) (q : Point) :
    Sew.spatial T M (-q).1 (-q).2 = Sew.spatial T M q.1 q.2 := by
  have h : quadratic (dual M) (-q).1 (-q).2 = quadratic (dual M) q.1 q.2 := by
    simp only [quadratic,Prod.fst_neg,Prod.snd_neg]
    ring
  rw [Sew.spatial,h]
  rfl

theorem profile_even (hn : 3 ≤ n) (t : ℝ) (y d : Coord n) (q : Space n) :
    profile hn t y d (-q) = profile hn t y d q := by
  refine lintegral_congr fun w => ?_
  unfold pinWeight spatialProduct
  exact prod_congr rfl fun i _ => spatial_even (2*t) (pinnedBlocks hn t y d w i) (q i)

def commonPeak (t : ℝ) := 1 / (2*π*(2*t))

theorem spatial_joint_lower {t : ℝ} (ht : 0 < t) {M N : Sym} (hm : good M) (hn : good N)
    (hM : M.a+M.d = 1) (hN : N.a+N.d = 1) :
    ENNReal.ofReal (commonPeak t) ≤
      ∫⁻ q : Point, Sew.spatial (2*t) M q.1 q.2 * Sew.spatial (2*t) N q.1 q.2 := by
  have hg := mid_good_blocks hm hn
  have htr : (midM M N).a + (midM M N).d = 1 := by simp only [midM]; linarith
  have hl := Real.sqrt_le_one.mpr (det_le hg htr)
  have hp := Real.sqrt_pos.mpr hg.2.2
  rw [spatial_integral hm hn (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [amplitude,commonPeak,← div_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply one_div_le_one_div_of_le (by positivity)
  exact mul_le_of_le_one_right (by positivity) hl

theorem fiber_pair_lower (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t) (a d b e : Coord n)
    {w z : Drivers n} (hw : ∀ i, good (pinnedBlocks hn t a d w i))
    (hz : ∀ i, good (pinnedBlocks hn t b e z i)) :
    (ENNReal.ofReal (commonPeak t))^n ≤
    ∫⁻ q, pinWeight hn t a d w q * pinWeight hn t b e z q := by
  let f := fun i (q : Point) => Sew.spatial (2*t) (pinnedBlocks hn t a d w i) q.1 q.2 *
    Sew.spatial (2*t) (pinnedBlocks hn t b e z i) q.1 q.2
  have hm (M : Sym) : Measurable (fun q : Point => Sew.spatial (2*t) M q.1 q.2) := by
    have h : MeasSym (fun _ : Point => M) := ⟨measurable_const,measurable_const,measurable_const⟩
    exact h.spatialM _ measurable_id
  have hf (i) : Measurable (f i) := (hm _).mul (hm _)
  have h (q : Space n) : pinWeight hn t a d w q * pinWeight hn t b e z q = ∏ i, f i (q i) := by
    simp only [pinWeight,spatialProduct,f,prod_mul_distrib]
  simp_rw [h]
  rw [volume_pi,lintegral_blocks _ _ hf]
  have h' := prod_le_prod' (s := univ) (f := fun _ : Fin n => ENNReal.ofReal (commonPeak t))
    (g := fun i => ∫⁻ q, f i q) (fun i _ => spatial_joint_lower ht (hw i) (hz i)
      (block_trace _ _ _ _ _ _) (block_trace _ _ _ _ _ _))
  simpa only [prod_const,card_univ,Fintype.card_fin] using h'

def sliceWeight (hn : 3 ≤ n) (t : ℝ) (y d : Coord n) :=
  ∫⁻ q, profile hn t 0 y q * profile hn t y d q

theorem slice_lower (hn : 3 ≤ n) {t : ℝ} (ht : 0 < t) (y d : Coord n) :
    ENNReal.ofReal (commonPeak t) ^ n ≤ sliceWeight hn t y d := by
  let P := batch n
  let f := fun (q : Space n) (w : Drivers n × Drivers n) =>
    pinWeight hn t 0 y w.1 q * pinWeight hn t y d w.2 q
  have hm : Measurable (Function.uncurry f) :=
    (weight_meas hn t 0 measurable_const (measurable_fst.comp measurable_snd) measurable_fst).mul
      (weight_meas hn t y measurable_const (measurable_snd.comp measurable_snd) measurable_fst)
  have h : sliceWeight hn t y d = ∫⁻ q, ∫⁻ w, f q w ∂P.prod P := by
    refine lintegral_congr fun q => ?_
    exact (lintegral_prod_mul
      (weight_meas hn t 0 (measurable_const (a := y)) measurable_id (measurable_const (a := q))).aemeasurable
      (weight_meas hn t y (measurable_const (a := d)) measurable_id (measurable_const (a := q))).aemeasurable).symm
  rw [h,lintegral_lintegral_swap hm.aemeasurable]
  have h₁ : ∀ᵐ w ∂P.prod P, ∀ i, good (pinnedBlocks hn t 0 y w.1 i) :=
    Measure.quasiMeasurePreserving_fst.ae (pinned_good hn ht 0 y)
  have h₂ : ∀ᵐ w ∂P.prod P, ∀ i, good (pinnedBlocks hn t y d w.2 i) :=
    Measure.quasiMeasurePreserving_snd.ae (pinned_good hn ht y d)
  calc
    _ = ∫⁻ _w, ENNReal.ofReal (commonPeak t) ^ n ∂P.prod P := by simp [P]
    _ ≤ _ := lintegral_mono_ae ((h₁.and h₂).mono fun w hw =>
      fiber_pair_lower hn ht _ _ _ _ hw.1 hw.2)

end Roots
end MaxwellNetwork
