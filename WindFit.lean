import WindLimit

/-! Projection onto the original well indicators, with an explicit pointwise formula and a best approximation inequality. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


def windWell (r : ℝ) (i : Fin n) : Set (Torus n) :=
  (fun b => (b,(0:Space n))) ⁻¹' tube (halfRay i,0) r

def windFit (r : ℝ) (a : Coord n) (y : Torus n) :=
  ∑ i, (windWell r i).indicator (fun _ => a i) y

theorem windFit_meas (hn : 3 ≤ n) (r : ℝ) (a : Coord n) : Measurable (windFit r a) :=
  Finset.measurable_sum _ fun i _ => measurable_const.indicator
    ((measurable_id.prodMk measurable_const) (tube_meas hn (halfRay i,0) r))

theorem windFit_at {r : ℝ} (hs : r ≤ 1/4) (a : Coord n) {x : State n} {i : Fin n}
    (hx : x ∈ well r i) : windFit r a x.val.1 = a i := by
  unfold windFit
  rw [sum_eq_single_of_mem i (mem_univ i),Set.indicator_of_mem (show x.val.1 ∈ windWell r i from hx)]
  intro j _ hj
  exact Set.indicator_of_not_mem
    (show x.val.1 ∉ windWell r j from fun h => Set.disjoint_left.mp (disjoint_wells hs hj) h hx) _

theorem windFit_range {r : ℝ} (hs : r ≤ 1/4) (a : Coord n) (x : State n) :
    (windFit r a x.val.1)^2 ≤ lengthSq a := by
  by_cases h : ∃ i, x ∈ well r i
  · obtain ⟨i,hi⟩ := h
    rw [windFit_at hs a hi]
    exact single_le_sum (f := fun j => (a j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  have hz : windFit r a x.val.1 = 0 := sum_eq_zero fun j _ =>
    Set.indicator_of_not_mem (show x.val.1 ∉ windWell r j from fun hj => h ⟨j,hj⟩) _
  rw [hz,zero_pow (by decide : 2 ≠ 0)]
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem windFit_square {r : ℝ} (hs : r ≤ 1/4) (a : Coord n) (f : Full n → ℝ) (x : State n) :
    (f x.val - windFit r a x.val.1)^2 =
      (f x.val)^2 - ∑ i, (well r i).indicator (fun z => 2*a i*f z.val - (a i)^2) x := by
  by_cases h : ∃ i, x ∈ well r i
  · obtain ⟨i,hi⟩ := h
    rw [windFit_at hs a hi,sum_eq_single_of_mem i (mem_univ i),Set.indicator_of_mem hi]
    · ring
    intro j _ hj
    exact Set.indicator_of_not_mem (fun h => Set.disjoint_left.mp (disjoint_wells hs hj) h hi) _
  have hz (i) : x ∉ well r i := fun hi => h ⟨i,hi⟩
  have he (i) : x.val.1 ∉ windWell r i := hz i
  simp [windFit,Set.indicator_of_not_mem,hz,he]

def windResidual (hn : 3 ≤ n) (T r : ℝ) (f : Full n → ℝ) :=
  ENNReal.ofReal (secondMoment hn T f - ‖scores hn T r f‖^2)

theorem wind_projection (hn : 3 ≤ n) {T r : ℝ} (ht : 0 < T) (hr : 0 < r)
    (hs : r ≤ 1/4) {f : Full n → ℝ} (hf : testClass f) (a : Coord n) :
    windResidual hn T r f ≤
      ∫⁻ x, ENNReal.ofReal ((f x.val - windFit r a x.val.1)^2) ∂maxwellMeasure hn T := by
  haveI := maxwell_probability hn ht
  let μ := maxwellMeasure hn T
  let F (x : State n) := f x.val
  let G (i : Fin n) := (well r i).indicator (fun x => 2*a i*F x - (a i)^2)
  have hm : MemLp F 2 μ := entry_mem hn ht hf none
  have hi : Integrable F μ := hm.integrable (by norm_num)
  have hg (i) : Integrable (G i) μ :=
    ((hi.const_mul _).sub (integrable_const _)).indicator (well_meas hn r i)
  have hsum : Integrable (fun x => ∑ i, G i x) μ :=
    integrable_finset_sum _ (fun i _ => hg i)
  have hd : Integrable (fun x => (f x.val-windFit r a x.val.1)^2) μ := by
    simp_rw [windFit_square hs]
    exact hm.integrable_sq.sub hsum
  rw [← ofReal_integral_eq_lintegral_ofReal hd (ae_of_all _ fun _ => sq_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  simp_rw [windFit_square hs]
  change secondMoment hn T f - _ ≤ ∫ x, (F x)^2 - ∑ i, G i x ∂μ
  rw [integral_sub hm.integrable_sq hsum,integral_finset_sum _ (fun i _ => hg i),
    PiLp.norm_sq_eq_of_L2]
  refine sub_le_sub le_rfl (sum_le_sum fun i _ => ?_)
  let m := μ.real (well r i)
  have hp : 0 < m := ENNReal.toReal_pos (well_mass_pos hn ht hr i).ne' (measure_ne_top _ _)
  unfold G
  rw [integral_indicator (well_meas hn r i),
    integral_sub (hi.restrict.const_mul _) (integrable_const _),integral_const_mul,
    setIntegral_const,smul_eq_mul,Real.norm_eq_abs,sq_abs]
  change 2*a i * (∫ x in well r i, F x ∂μ) - m*(a i)^2 ≤ ((∫ x in well r i, F x ∂μ)/√m)^2
  rw [div_pow,Real.sq_sqrt hp.le,le_div_iff₀ hp]
  nlinarith [sq_nonneg ((∫ x in well r i, F x ∂μ) - m*a i)]

end Roots
end MaxwellNetwork
