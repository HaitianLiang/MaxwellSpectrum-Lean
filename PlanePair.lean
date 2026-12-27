import LegRepresentation

/-! Tonelli reduction of the paired spatial density to the determinant of the joined covariance. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
open Pair.Rotating

namespace Sew
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  (B : PinnedGaussian μ) [IsProbabilityMeasure μ]

theorem spatial_integral {M N : Sym} (hm : good M) (hn : good N) {T : ℝ} (ht : 0 < T) :
    (∫⁻ q : Point, spatial T M q.1 q.2 * spatial T N q.1 q.2) =
      ENNReal.ofReal (amplitude (midM M N)/T) := by
  have H (A : Sym) : MeasSym (fun _ : Point => A) :=
    ⟨measurable_const,measurable_const,measurable_const⟩
  have h : Measurable (fun q : Point => spatial T M q.1 q.2 * spatial T N q.1 q.2) :=
    ((H M).spatialM T measurable_id).mul ((H N).spatialM T measurable_id)
  exact (lintegral_prod_symm _ (μ := volume) (ν := volume) h.aemeasurable).trans
    (overlap hm hn ht)

def overlapAvg (T a l b r : ℝ) :=
  ∫⁻ z : Ω × Ω, ENNReal.ofReal (amplitude
    (midM (matrix (T/2) a l (B.path z.1)) (matrix (T/2) b r (B.path z.2)))/T) ∂μ.prod μ

theorem overlap_avg {T : ℝ} (ht : 0 < T) (a l b r : ℝ) :
    (∫⁻ q, averaged B T a l q * averaged B T b r q) = overlapAvg B T a l b r := by
  let h := fun (q : Point) (z : Ω × Ω) => plane B T a l q z.1 * plane B T b r q z.2
  have hh : Measurable (Function.uncurry h) :=
    (plane_measurable B T a measurable_const measurable_fst (measurable_fst.comp measurable_snd)).mul
    (plane_measurable B T b measurable_const measurable_fst (measurable_snd.comp measurable_snd))
  have hp (q : Point) (a l : ℝ) : Measurable (plane B T a l q) :=
    plane_measurable B T a measurable_const measurable_const measurable_id
  calc
    _ = ∫⁻ q, ∫⁻ z, h q z ∂μ.prod μ := by
      apply lintegral_congr
      intro q
      exact (lintegral_prod_mul (hp q a l).aemeasurable (hp q b r).aemeasurable).symm
    _ = ∫⁻ z, ∫⁻ q, h q z ∂volume ∂μ.prod μ := lintegral_lintegral_swap hh.aemeasurable
    _ = _ := by
      apply lintegral_congr_ae
      have h₁ : ∀ᵐ z ∂μ.prod μ, good (matrix (T/2) a l (B.path z.1)) :=
        Measure.quasiMeasurePreserving_fst.ae (matrix_good B (half_pos ht) a l)
      have h₂ : ∀ᵐ z ∂μ.prod μ, good (matrix (T/2) b r (B.path z.2)) :=
        Measure.quasiMeasurePreserving_snd.ae (matrix_good B (half_pos ht) b r)
      filter_upwards [h₁,h₂] with z hm hn
      exact spatial_integral hm hn ht

theorem overlap_measurable (T a b : ℝ) {l r : ℝ → ℝ} (hl : Measurable l) (hr : Measurable r) :
    Measurable (fun x => overlapAvg B T a (l x) b (r x)) := by
  have h : MeasSym (fun z : ℝ × Ω × Ω =>
      midM (matrix (T/2) a (l z.1) (B.path z.2.1)) (matrix (T/2) b (r z.1) (B.path z.2.2))) :=
    (matrix_measurable B _ _ (hl.comp measurable_fst) (measurable_fst.comp measurable_snd)).middle
    (matrix_measurable B _ _ (hr.comp measurable_fst) (measurable_snd.comp measurable_snd))
  exact ((measurable_const.div (measurable_const.mul h.det.sqrt)).div_const T).ennreal_ofReal.lintegral_prod_right'

theorem pair_integral {T : ℝ} (ht : 0 < T) (a l b r : ℝ) :
    (∫⁻ q, single B T a l q * single B T b r q) =
      kernel1 T l * kernel1 T r * overlapAvg B T a l b r := by
  have he (q : Point) : single B T a l q * single B T b r q =
      kernel1 T l * kernel1 T r * (averaged B T a l q * averaged B T b r q) :=
    mul_mul_mul_comm _ _ _ _
  simp_rw [he]
  have h : kernel1 T l*kernel1 T r ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  rw [lintegral_const_mul' _ _ h,
    overlap_avg B ht]

end Sew

end Lift
end Vision
end BridgeSpectrum

