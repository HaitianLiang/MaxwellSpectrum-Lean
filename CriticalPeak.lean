import ExponentialGap

/-! Uniform heat-kernel estimates on compact sets of critical tilts. -/
noncomputable section
open Filter Real Set MeasureTheory
open scoped Topology
namespace BridgeSpectrum
namespace Vision
namespace Lift
namespace Trial
open Pair
open Sew Sew.Regularity
open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  (B : PinnedGaussian μ)

def weightAt (t : ℝ) := massScale t (π/2)
theorem weight_pos {t : ℝ} (ht : 0 < t) : 0 < weightAt t := by
  unfold weightAt massScale gaussian; positivity

def centerMass (t r : ℝ) :=
  weightAt t * (transition B t origin (target (π/2-t*r))).toReal

def centerLimit (ρ : ℝ) := exp (π*ρ/2) * ((1+exp (-π*ρ))*Pair.prW)

theorem center_pos (ρ : ℝ) : 0 < centerLimit ρ :=
  mul_pos (exp_pos _) (mul_pos (by positivity) Pair.prW_pos)

theorem weight_tilt {t : ℝ} (ht : 0 < t) (r : ℝ) :
    weightAt t = exp (π*r/2-t*r^2/2) * massScale t (π/2-t*r) := by
  unfold weightAt massScale gaussian
  have he : exp (π*r/2-t*r^2/2) * exp (-((π/2)^2)/(2*t)) =
      exp (-((π/2-t*r)^2)/(2*t)) := by
    rw [← exp_add]
    congr 1
    field_simp; ring
  rw [← he]; field_simp; ring

theorem center_limit (hB : BridgeLaw B)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {T r : ι → ℝ} {ρ : ℝ}
    (ht : Tendsto T l (𝓝[>] 0)) (hr : Tendsto r l (𝓝 ρ)) :
    Tendsto (fun i => centerMass B (T i) (r i)) l (𝓝 (centerLimit ρ)) := by
  have h := (((hr.const_mul π).div_const 2).sub
    (((tendsto_nhdsWithin_iff.mp ht).1.mul (hr.pow 2)).div_const 2)).rexp
  rw [zero_mul,zero_div,sub_zero] at h
  refine (h.mul (Sew.heat_limit B hB ht hr)).congr' ?_
  filter_upwards [(tendsto_nhdsWithin_iff.mp ht).2] with i hi
  rw [centerMass,weight_tilt hi, mul_assoc]

theorem uniform_center (hB : BridgeLaw B) {S : Set ℝ} (hs : IsCompact S) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ r ∈ S, centerMass B t r ≤ C := by
  refine hs.induction_on (p := fun s => ∃ C : ℝ, 0 < C ∧
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ r ∈ s, centerMass B t r ≤ C) ?_ ?_ ?_ ?_
  · exact ⟨1, one_pos, Eventually.of_forall fun _ _ h => h.elim⟩
  · rintro s w h ⟨C,hc,he⟩
    exact ⟨C,hc,he.mono fun _ hi r hr => hi r (h hr)⟩
  · rintro s w ⟨C,hc,he⟩ ⟨D,hd,hf⟩
    refine ⟨max C D,lt_max_of_lt_left hc,?_⟩
    filter_upwards [he,hf] with t ht ht'
    rintro r (h|h)
    · exact (ht r h).trans (le_max_left _ _)
    · exact (ht' r h).trans (le_max_right _ _)
  · intro ρ _
    have ht : Tendsto Prod.fst ((𝓝[>] (0:ℝ)) ×ˢ (𝓝 ρ)) (𝓝[>] 0) := tendsto_fst
    have he := (center_limit B hB ht tendsto_snd).eventually
      (gt_mem_nhds (lt_add_one (centerLimit ρ)))
    obtain ⟨_,h₁,Q,h₂,h₃⟩ := eventually_prod_iff.mp he
    exact ⟨{r | Q r},mem_nhdsWithin_of_mem_nhds h₂,centerLimit ρ+1,
      (center_pos ρ).trans (lt_add_one _),h₁.mono fun _ h r hr => (h₃ h hr).le⟩

omit [IsProbabilityMeasure μ] in
theorem rotate_center (T a x : ℝ) :
    series B T a x (0,0) = series B T 0 (x-a) (0,0) := by
  have hd (l : ℝ) (ω : Ω) : (matrix (T/2) a l (B.path ω)).det =
      (matrix (T/2) 0 l (B.path ω)).det := by
    apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
    rw [matrix,matrix,← turn_formula (leg_continuous B _ _ _ _),
      ← turn_formula (leg_continuous B _ _ _ _)]
    apply integral_congr_ae
    filter_upwards with y
    unfold Sew.turn Sew.angle
    rw [show a+l*y.2+√(T/2)*B.path ω y.2-(a+l*y.1+√(T/2)*B.path ω y.1) =
      0+l*y.2+√(T/2)*B.path ω y.2-(0+l*y.1+√(T/2)*B.path ω y.1) by ring]
  unfold series
  rw [sub_zero]
  apply tsum_congr
  intro n
  unfold single averaged
  congr 1
  apply lintegral_congr
  intro ω
  simp [plane,spatial,quadratic,hd]

theorem shifted_peak (hB : BridgeLaw B) {t C R : ℝ} (ht : 0 < t)
    (hc : ∀ r ∈ Icc (-R) R, centerMass B t r ≤ C)
    {a x : ℝ} (n : ℤ) (hx : |winding (x-a) n - π/2| ≤ t*R) (q : Point) :
    series B (2*t) a x q ≤ ENNReal.ofReal (C/weightAt t) := by
  let y := winding (x-a) n
  let r := (π/2-y)/t
  have hr : r ∈ Icc (-R) R := by
    apply abs_le.mp
    rw [abs_div,abs_of_pos ht,abs_sub_comm,div_le_iff₀ ht,mul_comm R]
    exact hx
  have h := hc r hr
  have he : π/2-t*r = y := by unfold r; field_simp; ring
  rw [centerMass,he] at h
  have hp : Function.Periodic (fun v => series B (2*t) 0 v (0,0)) π :=
    fun v => series_period B _ _ v _
  have hy : series B (2*t) 0 y (0,0) = series B (2*t) 0 (x-a) (0,0) := by
    simpa only [zsmul_eq_mul] using hp.zsmul n (x-a)
  refine (peak_bound B (by positivity) a x q).trans ?_
  rw [rotate_center,← hy]
  have h' : (series B (2*t) 0 y (0,0)).toReal ≤ C / weightAt t := by
    rw [le_div_iff₀ (weight_pos ht),mul_comm]
    simpa only [transition,origin,target,sub_zero] using h
  exact (le_of_eq (ENNReal.ofReal_toReal (finite_series B hB (by positivity) _ _ _)).symm).trans
    (ENNReal.ofReal_le_ofReal h')

end Trial
end Lift
end Vision
end BridgeSpectrum
