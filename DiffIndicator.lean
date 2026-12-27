import DiffWells

/-! Strictly positive well masses and normalized well indicators in the actual L² space. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


open Metric
open scoped RealInnerProductSpace

theorem prior_well_pos (hn : 3 ≤ n) {T r : ℝ} (ht : 0 < T) (hr : 0 < r) (i : Fin n) :
    0 < prior hn T (well r i) := by
  let b : Cover n := (halfRay i,0)
  let U := tube b r
  let g := U.indicator (fun _ => (1:ℝ≥0∞))
  have hu : MeasurableSet U := tube_meas hn _ _
  have hg : Measurable g := measurable_const.indicator hu
  have h := walk_likelihood hn (half_pos ht) (startPoint n) hg
  have he : (∫⁻ z, g z.val ∂prior hn T) = prior hn T (Subtype.val ⁻¹' U) := by
    have he' : (fun z : State n => g z.val) =
        (Subtype.val ⁻¹' U).indicator (fun _ => (1:ℝ≥0∞)) := by
      ext z
      by_cases hz : z.val ∈ U
      · rw [Set.indicator_of_mem (show z ∈ Subtype.val ⁻¹' U from hz)]
        exact Set.indicator_of_mem hz _
      rw [Set.indicator_of_not_mem (show z ∉ Subtype.val ⁻¹' U from hz)]
      exact Set.indicator_of_not_mem hz _
    rw [he',lintegral_indicator (measurable_subtype_coe hu)]
    simp
  have hsub : (Subtype.val ⁻¹' U) ⊆ well r i := by
    rintro x ⟨⟨y,q⟩,hy,he'⟩
    change (y,q) ∈ ball (halfRay i,0) r at hy
    rw [← ball_prod_same] at hy
    exact (well_iff _ _ _).mpr ⟨y,hy.1,(Prod.mk.inj he').1⟩
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  have hm : Measurable (fun z => likelihood hn (T/2) (quotientPoint z) (startPoint n) *
      g (quotientPoint z)) :=
    (joint_apply (likelihood_joint hn _) quotient_meas measurable_const).mul (hg.comp quotient_meas)
  rw [← he]
  refine lt_of_lt_of_eq ?_ h.symm
  rw [lintegral_pos_iff_support hm]
  apply (reference_pos (half_pos ht) b (half_sum i) hr).trans_le
  apply measure_mono
  intro z hz
  change quotientPoint z ∈ U at hz
  change likelihood hn (T/2) (quotientPoint z) (startPoint n) * g (quotientPoint z) ≠ 0
  rw [show g (quotientPoint z) = 1 from Set.indicator_of_mem hz _,mul_one]
  exact (density_pos hn (half_pos ht) _ _).ne'

theorem well_mass_pos (hn : 3 ≤ n) {T r : ℝ} (ht : 0 < T) (hr : 0 < r) (i : Fin n) :
    0 < maxwellMeasure hn T (well r i) := by
  refine pos_iff_ne_zero.mpr fun h => (prior_well_pos hn ht hr i).ne' ?_
  exact (condition_equivalent (prior hn T) hn (half_pos ht)
    (quotientPoint (ray (originIndex hn),0)) _ (well_meas hn r i)).mp h

theorem maxwell_probability (hn : 3 ≤ n) {T : ℝ} (ht : 0 < T) :
    IsProbabilityMeasure (maxwellMeasure hn T) := midpoint_probability hn ht _

def rawWell (hn : 3 ≤ n) {T : ℝ} (ht : 0 < T) (r : ℝ) (i : Fin n) : Physical hn T :=
  letI := maxwell_probability hn ht
  indicatorConstLp 2 (well_meas hn r i) (measure_ne_top _ _) (1:ℝ)

def unitWell (hn : 3 ≤ n) {T : ℝ} (ht : 0 < T) (r : ℝ) (i : Fin n) : Physical hn T :=
  ‖rawWell hn ht r i‖⁻¹ • rawWell hn ht r i

theorem unitWell_norm (hn : 3 ≤ n) {T r : ℝ} (ht : 0 < T) (hr : 0 < r) (i : Fin n) :
    ‖unitWell hn ht r i‖ = 1 := by
  haveI := maxwell_probability hn ht
  have h : 0 < ‖rawWell hn ht r i‖ := by
    unfold rawWell
    rw [norm_indicatorConstLp (by norm_num) (by norm_num)]
    have hp : 0 < (maxwellMeasure hn T).real (well r i) :=
      ENNReal.toReal_pos (well_mass_pos hn ht hr i).ne' (measure_ne_top _ _)
    rw [norm_one,one_mul]
    exact Real.rpow_pos_of_pos hp _
  rw [unitWell,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ h.ne']

theorem rawWell_perm (hn : 3 ≤ n) {T : ℝ} (ht : 0 < T) (r : ℝ) (σ : Perm n) (i : Fin n) :
    pull hn ht σ (rawWell hn ht r i) = rawWell hn ht r (σ i) := by
  haveI := maxwell_probability hn ht
  have h := Lp.indicatorConstLp_compMeasurePreserving (p := 2)
    (well_meas hn r i) (measure_ne_top _ _) (1:ℝ) (maxwell_invariant hn ht σ)
  simp only [perm_well] at h
  exact h

theorem unitWell_perm (hn : 3 ≤ n) {T : ℝ} (ht : 0 < T) (r : ℝ) (σ : Perm n) (i : Fin n) :
    pull hn ht σ (unitWell hn ht r i) = unitWell hn ht r (σ i) := by
  unfold unitWell
  rw [map_smul,← rawWell_perm hn ht r σ,(pull hn ht σ).norm_map]

end Roots
end MaxwellNetwork
