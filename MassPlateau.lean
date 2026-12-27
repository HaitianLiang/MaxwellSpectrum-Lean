import MassCosine

/-! Simultaneous angular plateaux on all components, flat off a set of exponentially small conditional probability. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


open scoped ContDiff

def bright (ρ : ℝ) (i : Fin n) : Set (Torus n) :=
  {z | ∀ j, j ≠ i → margin ρ < torusScore i z - torusScore j z}

def seam (n : ℕ) (ρ : ℝ) := (⋃ i : Fin n, bright ρ i)ᶜ

theorem bright_meas (ρ : ℝ) (i : Fin n) : MeasurableSet (bright ρ i) := by
  unfold bright
  simp_rw [Set.setOf_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_lt measurable_const ((score_meas _).sub (score_meas _))

theorem seam_meas (n : ℕ) (ρ : ℝ) : MeasurableSet (seam n ρ) :=
  (MeasurableSet.iUnion (bright_meas _)).compl

theorem bright_lift {ρ : ℝ} (hp : 0 < ρ) (hr : ρ < 1/2) (i : Fin n)
    {y : Coord n} (hy : lengthSq (y-halfRay i) < ρ^2/2) : project y ∈ bright ρ i :=
  phase_margin hp hr y i hy

theorem seam_rate (hn : 3 ≤ n) {ρ u : ℝ} (hp : 0 < ρ) (hr : ρ < 1/2) (hu : u < ρ^2) :
    Tendsto (fun T => exp (u/T) * (maxwellMeasure hn T).real (angularEvent (seam n ρ)))
      (𝓝[>] 0) (𝓝 0) := by
  let i := originIndex hn
  have hp' := min_nonnegative i
  refine angular_decay hn i (seam_meas n ρ) (cost_outside i
    (R := ρ^2/2) (by nlinarith) ?_) (by linarith) (by positivity)
  intro y hy j
  exact le_of_not_gt (fun h => hy (Set.mem_iUnion.mpr ⟨j,bright_lift hp hr j h⟩))

def plateau (ρ : ℝ) (i : Fin n) (x : Full n) :=
  ∏ j ∈ Finset.univ.erase i, smoothTransition ((torusScore i x.1 - torusScore j x.1) / margin ρ)

theorem plateau_range (ρ : ℝ) (i : Fin n) (x : Full n) :
    0 ≤ plateau ρ i x ∧ plateau ρ i x ≤ 1 :=
  ⟨prod_nonneg fun _ _ => smoothTransition.nonneg _,
    prod_le_one (fun _ _ => smoothTransition.nonneg _) (fun _ _ => smoothTransition.le_one _)⟩

theorem plateau_smooth (ρ : ℝ) (i : Fin n) : ContDiff ℝ ∞ (plateau ρ i ∘ quotientPoint) := by
  change ContDiff ℝ ∞ (fun z : Cover n => ∏ j ∈ Finset.univ.erase i,
    smoothTransition ((phaseScore i z.1 - phaseScore j z.1) / margin ρ))
  refine contDiff_prod fun j _ => ?_
  exact smoothTransition.contDiff.comp
    ((((phase_smooth i).comp contDiff_fst).sub ((phase_smooth j).comp contDiff_fst)).div_const _)

theorem plateau_value {ρ : ℝ} (h : 0 < margin ρ) (i j : Fin n)
    (x : Full n) (hx : x.1 ∈ bright ρ j) :
    plateau ρ i x = if j=i then 1 else 0 := by
  by_cases he : j=i
  · subst j
    rw [if_pos rfl]
    exact prod_eq_one fun k hk => smoothTransition.one_of_one_le
      ((one_le_div h).mpr (hx k (mem_erase.mp hk).1).le)
  rw [if_neg he]
  exact prod_eq_zero (mem_erase.mpr ⟨he,mem_univ j⟩) (smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith [hx i (Ne.symm he)]) h.le))

theorem bright_open (ρ : ℝ) (i : Fin n) : IsOpen (project ⁻¹' bright ρ i) := by
  change IsOpen {y : Coord n | ∀ j, j ≠ i → margin ρ < phaseScore i y - phaseScore j y}
  simp_rw [Set.setOf_forall]
  exact isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
    isOpen_lt continuous_const ((phase_smooth _).continuous.sub (phase_smooth _).continuous)

theorem plateau_flat (hn : 3 ≤ n) {ρ : ℝ} (hm : 0 < margin ρ)
    (i : Fin n) (u : Dir n) (x : State n) (hx : x ∉ angularEvent (seam n ρ)) :
    component hn (plateau ρ i) x (some u) = 0 := by
  have h : x.val.1 ∈ ⋃ j, bright ρ j := by
    change x.val.1 ∉ (⋃ j, bright ρ j)ᶜ at hx
    exact not_not.mp hx
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp h
  let y := liftState hn x.val
  have ht : Continuous (fun s : ℝ => (runField y s u).1) := by
    simp only [run_line]
    fun_prop
  have he : (runField y 0 u).1 ∈ project ⁻¹' bright ρ j := by
    rw [run_line,zero_smul,add_zero]
    change (quotientPoint (liftState hn x.val)).1 ∈ bright ρ j
    rwa [liftState_spec]
  have hv : (fun s => plateau ρ i (curve hn x u s)) =ᶠ[𝓝 (0:ℝ)]
      (fun _ => if j=i then (1:ℝ) else 0) := by
    filter_upwards [(ht.tendsto 0).eventually ((bright_open ρ j).mem_nhds he)] with s hs
    exact plateau_value hm i j _ hs
  rw [component,hv.deriv_eq,deriv_const]

theorem well_bright {ρ r : ℝ} (hp : 0 < ρ) (hr : ρ < 1/2) (h : n*r^2 < ρ^2/2)
    (j : Fin n) {x : State n} (hx : x ∈ well r j) : x.val.1 ∈ bright ρ j := by
  obtain ⟨y,hy,he⟩ := (well_iff _ _ _).mp hx
  rw [← he]
  apply bright_lift hp hr
  have hl : lengthSq (y-halfRay j) ≤ ∑ _k : Fin n, r^2 := by
    refine sum_le_sum fun k _ => ?_
    have ha := (dist_le_pi_dist y (halfRay j) k).trans_lt (Metric.mem_ball.mp hy)
    rw [Real.dist_eq] at ha
    rw [Pi.sub_apply,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ha.le 2
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hl
  exact hl.trans_lt h

end Roots
end MaxwellNetwork
