import WindApprox

/-! The product of the true angular law and Lebesgue measure on a spatial ball of radius T/2 is uniformly dominated by the full law. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


open Metric

def windFloor (n : ℕ) := ENNReal.ofReal ((1/(4*π))^n) * (cushion n)^2
def windPatchConst (n : ℕ) := (windFloor n)⁻¹ * (windLoss n * n)

theorem windFloor_pos (n : ℕ) : 0 < windFloor n := by
  apply pos_iff_ne_zero.mpr
  exact mul_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    (pow_ne_zero _ (ENNReal.ofReal_pos.mpr (exp_pos _)).ne')

theorem windPatchConst_finite (hn : 3 ≤ n) : windPatchConst n < ⊤ :=
  ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (windFloor_pos n))
    (ENNReal.mul_lt_top (windLoss_finite hn) (by simp))

theorem windFloor_eq (n : ℕ) {T : ℝ} (ht : 0 < T) :
    windFloor n = windPower n T * (prefloor n (T/2) * cushion n ^ 2) := by
  have h := congrArg ENNReal.ofReal (peak_product n (half_pos ht))
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (half_pos ht).le,
    ENNReal.ofReal_toReal (prefloor_finite n _).ne] at h
  rw [windFloor,← h,mul_assoc,windPower]

theorem windMass_eq (hn : 3 ≤ n) (T : ℝ) (i : Fin n) : massFactor hn T (ray i) = windMass hn T := by
  let j := originIndex hn
  have he : quotientPoint (ray i,0) = quotientPoint (ray j,0) := Prod.ext (same_endpoint _ _) rfl
  have hw : wrapped (T/2) (ray i) = wrapped (T/2) (ray j) := by
    rw [← windShift_eq j i,wrapped_periodic]
  rw [windMass,massFactor,massFactor,he,hw]

def windPatch (t : ℝ) (g : Full n → ℝ≥0∞) (a : Torus n) :=
  ∫⁻ q in ball (0:Space n) t, g (a,q)

theorem windPatch_meas (t : ℝ) {g : Full n → ℝ≥0∞} (hg : Measurable g) :
    Measurable (windPatch t g) := hg.lintegral_prod_right'

theorem wind_patch_one (hn : 3 ≤ n) {T : ℝ} (ht : 0 < T) (hv : speed n (T/2) ≤ 1)
    (i : Fin n) {g : Full n → ℝ≥0∞} (hg : Measurable g) :
    prefloor n (T/2) * cushion n ^ 2 * (windScale hn T *
      windCloud (T/2) i (windPatch (T/2) g)) ≤ ∫⁻ z, g z.val ∂maxwellMeasure hn T := by
  have h := patch_minor hn ht hv i hg
  change (prefloor n (T/2) * cushion n)^2 *
    windIntegral (T/2) (ray i) (windPatch (T/2) g) ≤ _ at h
  rw [wind_ray ht i (windPatch_meas _ hg),windMass_eq] at h
  have hh := mul_le_mul_left' h (windMass hn T)⁻¹
  rw [← mul_assoc _ (windMass hn T),wind_cancel hn ht,one_mul] at hh
  refine le_trans (le_of_eq ?_) hh
  rw [windScale,mul_pow,sq (prefloor _ _)]
  ac_rfl

theorem wind_patch (hn : 3 ≤ n) {T : ℝ} (ht : 0 < T) (hu : T/2 ≤ 1) (hv : speed n (T/2) ≤ 1)
    {g : Full n → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ q in ball (0:Space n) (T/2), windObservable hn T (fun a => g (a,q))) ≤
      windPatchConst n * ∫⁻ z, g z.val ∂maxwellMeasure hn T := by
  haveI := maxwell_probability hn ht
  have hme : Measurable (fun p : Space n × State n => g (p.2.val.1,p.1)) :=
    hg.comp ((measurable_subtype_coe.fst.comp measurable_snd).prodMk measurable_fst)
  have he : (∫⁻ q in ball (0:Space n) (T/2), windObservable hn T (fun a => g (a,q))) =
      windObservable hn T (windPatch (T/2) g) := by
    exact lintegral_lintegral_swap (f := fun q (x : State n) => g (x.val.1,q)) hme.aemeasurable
  let c := prefloor n (T/2) * cushion n ^ 2
  have h : windFloor n * windObservable hn T (windPatch (T/2) g) ≤
      windLoss n * n * ∫⁻ z, g z.val ∂maxwellMeasure hn T := by
    rw [windFloor_eq n ht,mul_comm (windPower n T),mul_assoc]
    refine (mul_le_mul_left' (wind_dominates hn ht hu hv (windPatch_meas _ hg)) c).trans ?_
    rw [mul_assoc (windLoss _),mul_left_comm c,mul_sum,mul_sum]
    have hh := sum_le_sum (s := Finset.univ) fun i _ => wind_patch_one hn ht hv i hg
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
    rw [mul_assoc (windLoss _) (n:ℝ≥0∞)]
    exact mul_le_mul_left' hh _
  have hfin : windFloor n < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
  have hh := mul_le_mul_left' h (windFloor n)⁻¹
  rw [← mul_assoc,ENNReal.inv_mul_cancel (windFloor_pos n).ne' hfin.ne,one_mul,← mul_assoc] at hh
  rw [he]
  exact hh

end Roots
end MaxwellNetwork
