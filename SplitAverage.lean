import SplitNormal

/-! Convolution over the spatial variables before averaging over independent bridge samples. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
open Pair.Rotating
namespace Sew
open scoped ENNReal
namespace Cut
open Offset

variable (C : Ratio)
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  (B : PinnedGaussian μ) [IsProbabilityMeasure μ] (p : Point)
def overlapAvg (T a l b r : ℝ) :=
  ∫⁻ z : Ω × Ω, (pdf (2*T)
    (mix C (matrix (T*C.r) a l (B.path z.1)) (matrix (T*C.h) b r (B.path z.2))) p) ∂μ.prod μ

theorem overlap_avg {T : ℝ} (ht : 0 < T) (a l b r : ℝ) :
    (∫⁻ q, averaged B (2*(T*C.r)) a l q * averaged B (2*(T*C.h)) b r (q-p)) = overlapAvg C B p T a l b r := by
  let h := fun (q : Point) (z : Ω × Ω) => plane B (2*(T*C.r)) a l q z.1 * plane B (2*(T*C.h)) b r (q-p) z.2
  have hh : Measurable (Function.uncurry h) :=
    (plane_measurable B (2*(T*C.r)) a measurable_const measurable_fst (measurable_fst.comp measurable_snd)).mul
    (plane_measurable B (2*(T*C.h)) b measurable_const (measurable_fst.sub measurable_const) (measurable_snd.comp measurable_snd))
  have hp (q : Point) (S a l : ℝ) : Measurable (plane B S a l q) :=
    plane_measurable B S a measurable_const measurable_const measurable_id
  calc
    _ = ∫⁻ q, ∫⁻ z, h q z ∂μ.prod μ := by
      apply lintegral_congr
      intro q
      exact (lintegral_prod_mul (hp q (2*(T*C.r)) a l).aemeasurable (hp (q-p) (2*(T*C.h)) b r).aemeasurable).symm
    _ = ∫⁻ z, ∫⁻ q, h q z ∂volume ∂μ.prod μ := lintegral_lintegral_swap hh.aemeasurable
    _ = _ := by
      apply lintegral_congr_ae
      have h₁ : ∀ᵐ z ∂μ.prod μ, good (matrix (T*C.r) a l (B.path z.1)) :=
        Measure.quasiMeasurePreserving_fst.ae (matrix_good B (mul_pos ht C.rp) a l)
      have h₂ : ∀ᵐ z ∂μ.prod μ, good (matrix (T*C.h) b r (B.path z.2)) :=
        Measure.quasiMeasurePreserving_snd.ae (matrix_good B (mul_pos ht C.hp) b r)
      filter_upwards [h₁,h₂] with z hm hn
      simp only [h,plane,show 2*(T*C.r)/2=T*C.r by ring,show 2*(T*C.h)/2=T*C.h by ring]
      exact convolve C hm hn ht p

theorem overlap_measurable (T a b : ℝ) {l r : ℝ → ℝ} (hl : Measurable l) (hr : Measurable r) :
    Measurable (fun x => overlapAvg C B p T a (l x) b (r x)) := by
  have h : MeasSym (fun z : ℝ × Ω × Ω =>
      mix C (matrix (T*C.r) a (l z.1) (B.path z.2.1)) (matrix (T*C.h) b (r z.1) (B.path z.2.2))) :=
    mix_meas C (matrix_measurable B _ _ (hl.comp measurable_fst) (measurable_fst.comp measurable_snd))
    (matrix_measurable B _ _ (hr.comp measurable_fst) (measurable_snd.comp measurable_snd))
  exact (h.spatialM (2*T) (measurable_const (a := p))).lintegral_prod_right'

theorem pair_integral {T : ℝ} (ht : 0 < T) (a l b r : ℝ) :
    (∫⁻ q, single B (2*(T*C.r)) a l q * single B (2*(T*C.h)) b r (q-p)) =
      kernel1 (2*(T*C.r)) l * kernel1 (2*(T*C.h)) r * overlapAvg C B p T a l b r := by
  have he (q : Point) : single B (2*(T*C.r)) a l q * single B (2*(T*C.h)) b r (q-p) =
      kernel1 (2*(T*C.r)) l * kernel1 (2*(T*C.h)) r * (averaged B (2*(T*C.r)) a l q * averaged B (2*(T*C.h)) b r (q-p)) :=
    mul_mul_mul_comm _ _ _ _
  simp_rw [he]
  have h : kernel1 (2*(T*C.r)) l*kernel1 (2*(T*C.h)) r ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  rw [lintegral_const_mul' _ _ h,
    overlap_avg C B p ht]

end Cut
end Sew
end Lift
end Vision
end BridgeSpectrum
