import SectorUnfold

/-! The glued angular fluctuation accounts for each winding sector at finite time. -/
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
  (B : PinnedGaussian μ) [IsProbabilityMeasure μ] {K : Kernel Pose}

theorem glue_sector {T : ℝ} (ht : 0 < T) (d : ℝ) {S : Set ℝ}
    (hS : MeasurableSet S) (j : ℤ) :
    (∫⁻ x, density B T d S j x) = prefactor T (winding d j) *
      ∫⁻ z, ENNReal.ofReal (contribution T d j S (paste B z) / T) ∂space μ := by
  have hm : Measurable (fun z => contribution T d j S (paste B z)) :=
    (joined B).noise.measurable_term T d j hS
  have h : Measurable (fun x => x-winding d j) := by fun_prop
  unfold density
  rw [normal_integral ht (winding d j)
    (g := fun x => tag S x * overlapAvg B T 0 x d (x-winding d j))
    ((tag_measurable hS).mul (overlap_measurable B T 0 d measurable_id h)),
    space,lintegral_prod _ (hm.div_const T).ennreal_ofReal.aemeasurable]
  congr 1
  apply lintegral_congr
  intro v
  have hv : tag S (center T (winding d j) v) ≠ ⊤ := by
    simp only [tag,indicator]
    split <;> simp
  rw [overlapAvg,← lintegral_const_mul' _ _ hv]
  apply lintegral_congr
  intro z
  rw [contribution,glue_mid]
  change tag S (center T (winding d j) v) * _ =
    ENNReal.ofReal (S.indicator (fun _ =>
      amplitude (covariance (liftPath T (winding d j) (paste B (v,z)))))
      (center T (winding d j) v) / T)
  rw [glue_cov B T d j (v,z) _ rfl]
  by_cases hh : center T (winding d j) v ∈ S
  · simp only [tag,indicator_of_mem hh,one_mul]
  · simp only [tag,indicator_of_not_mem hh,zero_mul,zero_div,ENNReal.ofReal_zero]

theorem glue_real {T : ℝ} (ht : 0 < T) (d : ℝ) {S : Set ℝ}
    (hS : MeasurableSet S) (j : ℤ) :
    (∫⁻ x, density B T d S j x).toReal =
      gaussian T (winding d j) * (joined B).noise.average T d j S / (T*√(2*π*T)) := by
  have hm : Measurable (fun z => contribution T d j S (paste B z)) :=
    (joined B).noise.measurable_term T d j hS
  have hn : 0 ≤ᶠ[ae (space μ)] (fun z => contribution T d j S (paste B z) / T) :=
    Eventually.of_forall fun z => div_nonneg (contribution_bounds T d j S _).1 ht.le
  rw [glue_sector B ht d hS j,prefactor,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by unfold gaussian; positivity),
    ← integral_eq_lintegral_of_nonneg_ae hn (hm.div_const T).aestronglyMeasurable,integral_div]
  change _ * ((joined B).noise.average T d j S / T) = _
  ring


theorem finite_sum {T : ℝ} (ht : 0 < T) (ht' : T ≤ 2)
    (hvol : K.vol = (volume : Measure Pose).restrict fundamental)
    (R : Represents K B) (d : ℝ) {S : Set ℝ} (hS : MeasurableSet S)
    (hp : ∀ u, u+π ∈ S ↔ u ∈ S) :
    (∑' j : ℤ, ∫⁻ x, density B T d S j x) ≠ ⊤ := by
  rw [← unroll B ht ht' hvol R d hS hp]
  have ha := setLIntegral_le_lintegral (μ := K.vol) (angularSet S) (K.weight T origin (target d))
  exact ne_top_of_le_ne_top (K.norm_finite ht origin (target d)) ha

theorem all_sectors {T : ℝ} (ht : 0 < T) (ht' : T ≤ 2)
    (hvol : K.vol = (volume : Measure Pose).restrict fundamental)
    (R : Represents K B) (d : ℝ) {S : Set ℝ} (hS : MeasurableSet S)
    (hp : ∀ u, u+π ∈ S ↔ u ∈ S) :
    (∫⁻ z in angularSet S, K.weight T origin (target d) z ∂K.vol).toReal =
      (joined B).noise.raw T d S / (T*√(2*π*T)) := by
  have hf := finite_sum B ht ht' hvol R d hS hp
  rw [unroll B ht ht' hvol R d hS hp, ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top hf),
    Noise.raw,← tsum_div_const]
  exact tsum_congr (glue_real B ht d hS)

theorem disintegration (hvol : K.vol = (volume : Measure Pose).restrict fundamental)
    (R : Represents K B) : Disintegration K (joined B).noise := by
  intro T ht ht' d _ S hS hp
  exact all_sectors B ht (by linarith) hvol R d hS hp

end Sew

end Lift
end Vision
end BridgeSpectrum

