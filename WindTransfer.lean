import WindScale

/-! Transfer a uniform two-sample bound to the genuine posterior by independent conditioning in the two coordinates. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


theorem wind_transfer (hn : 3 ≤ n) {T : ℝ} (ht : 0 < T) (hs : T/2 ≤ 1)
    (hv : speed n (T/2) ≤ 1) {g : Torus n → ℝ≥0∞} (hg : Measurable g)
    {B : ℝ≥0∞} (hb : ∀ i, windScale hn T *
      (∫⁻ x, g (windPoint (T/2) i x) ∂windBase n) ≤ B) :
    ENNReal.ofReal (T/2)^n * windObservable hn T g ≤ windLoss n * n * B := by
  refine (wind_dominates hn ht hs hv hg).trans ?_
  rw [mul_assoc,mul_sum]
  have h (i) : windScale hn T * windCloud (T/2) i g ≤ B := by
    rw [windCloud_eq (half_pos ht) i hg]
    exact hb i
  have hu := sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hu
  exact (mul_le_mul_left' hu _).trans (le_of_eq (mul_assoc _ _ _).symm)

def windDouble (hn : 3 ≤ n) (T : ℝ) (G : Torus n → Torus n → ℝ≥0∞) :=
  windObservable hn T (fun a => windObservable hn T (G a))

theorem wind_tensor (hn : 3 ≤ n) {T : ℝ} (ht : 0 < T) (hs : T/2 ≤ 1)
    (hv : speed n (T/2) ≤ 1) {G : Torus n → Torus n → ℝ≥0∞}
    (hg : Measurable (Function.uncurry G))
    {B : ℝ≥0∞} (hb : ∀ i j, windScale hn T * (windScale hn T *
      (∫⁻ p, G (windPoint (T/2) i p.1) (windPoint (T/2) j p.2) ∂windTwin n)) ≤ B) :
    ENNReal.ofReal (T/2)^(2*n) * windDouble hn T G ≤ (windLoss n * n)^2 * B := by
  haveI := maxwell_probability hn ht
  let t := T/2
  let μ := maxwellMeasure hn T
  let w := windScale hn T
  let c := ENNReal.ofReal t ^ n
  let J (a : Torus n) := windObservable hn T (G a)
  have hJ : Measurable J := (joint_apply hg (measurable_fst (β := State n))
    (measurable_subtype_coe.fst.comp measurable_snd)).lintegral_prod_right'
  have h : c * windDouble hn T G = windObservable hn T (fun a => c * J a) :=
    (lintegral_const_mul _ (hJ.comp measurable_subtype_coe.fst)).symm
  rw [mul_comm 2 n,pow_mul,sq,sq,mul_assoc,mul_assoc]
  change c * (c * windDouble hn T G) ≤ _
  rw [h]
  refine wind_transfer hn ht hs hv (measurable_const.mul hJ) (fun i => ?_)
  let F (x : Coord n) (b : Torus n) := G (windPoint t i x) b
  have hF : Measurable (Function.uncurry F) := hg.comp
    (((windPoint_meas t i).comp measurable_fst).prodMk measurable_snd)
  let L (b : Torus n) := ∫⁻ x, F x b ∂windBase n
  have hL : Measurable L := hF.lintegral_prod_left'
  have he : w * (∫⁻ x, c * J (windPoint t i x) ∂windBase n) =
      c * windObservable hn T (fun b => w * L b) := by
    have hu : Measurable (fun p : Coord n × State n => F p.1 p.2.val.1) :=
      hF.comp (measurable_fst.prodMk (measurable_subtype_coe.fst.comp measurable_snd))
    have hh : Measurable (fun x => J (windPoint t i x)) := hJ.comp (windPoint_meas t i)
    have hl : Measurable (fun z : State n => L z.val.1) := hL.comp measurable_subtype_coe.fst
    rw [lintegral_const_mul _ hh,mul_left_comm,windObservable,lintegral_const_mul _ hl]
    congr 2
    change (∫⁻ x, ∫⁻ z, F x z.val.1 ∂μ ∂windBase n) = _
    exact lintegral_lintegral_swap (f := fun x (z : State n) => F x z.val.1) hu.aemeasurable
  refine he.le.trans (wind_transfer hn ht hs hv (measurable_const.mul hL) (fun j => ?_))
  have hm : Measurable (fun p : WindPair n => F p.1 (windPoint t j p.2)) :=
    hF.comp (measurable_fst.prodMk ((windPoint_meas _ _).comp measurable_snd))
  have hu : Measurable (fun y => L (windPoint t j y)) := hL.comp (windPoint_meas _ _)
  change w * (∫⁻ y, w * L (windPoint t j y) ∂windBase n) ≤ B
  rw [lintegral_const_mul _ hu]
  have hh := hb i j
  change w * (w * (∫⁻ p, F p.1 (windPoint t j p.2) ∂windTwin n)) ≤ B at hh
  rw [windTwin,lintegral_prod_symm _ hm.aemeasurable] at hh
  exact hh

end Roots
end MaxwellNetwork
