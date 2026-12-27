import WindLocal

/-! Random comparison constants chosen simultaneously for all labels. The diagonal rotation controls their total approximation cost without crossing any saddle. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


def windSample (t : ℝ) (g : Torus n → ℝ) (x : Coord n) : Coord n :=
  fun i => g (windPoint t i x)

def windSelf (hn : 3 ≤ n) (T : ℝ) (g : Torus n → ℝ) (i : Fin n) (x : Coord n) :=
  windScale hn T * ∫⁻ y, windDiff g (windPoint (T/2) i y) (windPoint (T/2) i x) ∂windBase n

def windNorm (hn : 3 ≤ n) (T : ℝ) (g : Torus n → ℝ) :=
  windObservable hn T (fun a => ENNReal.ofReal ((g a)^2))

def windSampleSq (hn : 3 ≤ n) (T : ℝ) (g : Torus n → ℝ) (x : Coord n) :=
  windScale hn T * ENNReal.ofReal (lengthSq (windSample (T/2) g x))

variable (hn : 3 ≤ n) {T : ℝ} {g : Torus n → ℝ}

include hn in
theorem windSelf_joint (T : ℝ) (hg : WindSmooth g) (i : Fin n) :
    Measurable (fun p : WindPair n => windDiff g
      (windPoint (T/2) i p.1) (windPoint (T/2) i p.2)) := by
  have h := (windSmooth_meas hn hg).comp (windPoint_meas (T/2) i)
  exact (((h.comp measurable_fst).sub (h.comp measurable_snd)).pow_const (2:ℕ)).ennreal_ofReal

theorem windSelf_meas (T : ℝ) (hg : WindSmooth g) (i : Fin n) :
    Measurable (windSelf hn T g i) :=
  measurable_const.mul (windSelf_joint hn T hg i).lintegral_prod_left'

theorem windSampleSq_meas (T : ℝ) (hg : WindSmooth g) : Measurable (windSampleSq hn T g) :=
  measurable_const.mul (Finset.measurable_sum _ fun i _ =>
    (((windSmooth_meas hn hg).comp (windPoint_meas (T/2) i)).pow_const (2:ℕ))).ennreal_ofReal

theorem windSelf_bound (ht : 0 < T) (hs : T/2 ≤ 1) (hg : WindSmooth g) (i : Fin n) :
    (∫⁻ x, windSelf hn T g i x ∂windBase n) ≤ 3 * (windMoment n * (2 * windEnergy hn T g)) := by
  have h := wind_bridge hn ht hs i i hg
  have hm := windSelf_joint hn T hg i
  rw [windToll_same,one_mul,← two_mul,windTwin,lintegral_prod_symm _ hm.aemeasurable] at h
  have h' := mul_le_mul_left' h (windScale hn T)
  rw [mul_left_comm (windScale hn T) 3,mul_left_comm (windScale hn T) (windMoment n),
    mul_left_comm (windScale hn T) 2] at h'
  rw [show windSelf hn T g i = (fun x => windScale hn T *
    ∫⁻ y, windDiff g (windPoint (T/2) i y) (windPoint (T/2) i x) ∂windBase n) from rfl,
    lintegral_const_mul _ hm.lintegral_prod_left']
  exact h'.trans (mul_le_mul_left' (mul_le_mul_left'
    (mul_le_mul_left' (wind_dominated hn ht i (windFee_meas hn hg)) _) _) _)

theorem windSampleSq_bound (ht : 0 < T) (hg : WindSmooth g) :
    (∫⁻ x, windSampleSq hn T g x ∂windBase n) ≤ n * windNorm hn T g := by
  let G := fun a => ENNReal.ofReal ((g a)^2)
  have hm : Measurable G := ((windSmooth_meas hn hg).pow_const (2:ℕ)).ennreal_ofReal
  have he (x) : windSampleSq hn T g x = ∑ i, windScale hn T * G (windPoint (T/2) i x) := by
    rw [windSampleSq,lengthSq,ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),mul_sum]
    rfl
  have hh (i : Fin n) : Measurable (fun x => G (windPoint (T/2) i x)) :=
    hm.comp (windPoint_meas _ _)
  simp_rw [he]
  rw [lintegral_finset_sum _ (fun i _ => measurable_const.mul (hh i))]
  refine le_trans (b := ∑ _i : Fin n, windNorm hn T g) (sum_le_sum fun i _ => ?_) ?_
  · rw [lintegral_const_mul _ (hh i)]
    have h := wind_dominated hn ht i hm
    rw [windCloud_eq (half_pos ht) i hm] at h
    exact h
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,le_refl]

end Roots
end MaxwellNetwork
