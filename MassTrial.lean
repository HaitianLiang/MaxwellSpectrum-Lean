import MassCore

/-! A concrete angular trial in the relaxed domain and its energy estimate, with no recovery or localization hypothesis. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


open scoped RealInnerProductSpace

theorem l2_indicator_upper {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (f : Lp ℝ 2 μ) {S : Set X} (hS : MeasurableSet S) {C : ℝ}
    (he : ∀ᵐ x ∂μ, ‖f x‖ ≤ C ∧ (x ∉ S → f x = 0)) : ‖f‖^2 ≤ μ.real S * C^2 := by
  have h : Integrable (S.indicator (fun _ => C^2)) μ := (integrable_const _).indicator hS
  rw [Pair.l2_square]
  refine (integral_mono_ae (Lp.memLp f).integrable_sq h ?_).trans (le_of_eq ?_)
  · filter_upwards [he] with x hx
    by_cases hh : x ∈ S
    · rw [Set.indicator_of_mem hh,← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hx.1 _
    rw [Set.indicator_of_not_mem hh,hx.2 hh]
    simp
  rw [integral_indicator hS,setIntegral_const,smul_eq_mul]

theorem l2_indicator_lower {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (f : Lp ℝ 2 μ) {S : Set X} (hS : MeasurableSet S) {c : ℝ}
    (he : ∀ᵐ x ∂μ, x ∈ S → f x = c) : μ.real S * c^2 ≤ ‖f‖^2 := by
  have h : Integrable (S.indicator (fun _ => c^2)) μ := (integrable_const _).indicator hS
  rw [Pair.l2_square]
  refine le_trans (le_of_eq ?_) (integral_mono_ae h (Lp.memLp f).integrable_sq ?_)
  · rw [integral_indicator hS,setIntegral_const,smul_eq_mul]
  filter_upwards [he] with x hx
  by_cases hh : x ∈ S
  · rw [Set.indicator_of_mem hh,hx hh]
  rw [Set.indicator_of_not_mem hh]
  exact sq_nonneg _

variable (hn : 3 ≤ n) {ρ : ℝ}

theorem trial_family (hm : 0 < margin ρ) (i : Fin n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 0 < T → ∃ v : formDomain hn T,
      (⇑(inclusion hn T v) =ᵐ[maxwellMeasure hn T] (fun x => plateau ρ i x.val)) ∧
      energy (inclusion hn T) v ≤ (maxwellMeasure hn T).real (angularEvent (seam n ρ)) * C := by
  choose B _ hb using (fun u => phase_entry_bound hn ρ i (some u))
  refine ⟨∑ u, (B u)^2,sum_nonneg (fun _ _ => sq_nonneg _),?_⟩
  intro T ht
  haveI := maxwell_probability hn ht
  obtain ⟨w,hw,hg⟩ := plateau_graph hn ρ i ht
  obtain ⟨v,hv,hv'⟩ := minimal_lift hn T hw
  refine ⟨v,by rw [hv]; exact hg none,?_⟩
  have hu : energy (inclusion hn T) v ≤ jetCost hn w := by
    rw [energy,jet_split,hv]
    exact sub_le_sub (pow_le_pow_left₀ (norm_nonneg _) (hv' _ hw rfl) _) le_rfl
  refine hu.trans ?_
  rw [mul_sum]
  refine sum_le_sum fun u _ => l2_indicator_upper (w (some u)) (event_meas (seam_meas n ρ)) ?_
  filter_upwards [hg (some u)] with x hx
  rw [hx]
  exact ⟨hb u x,plateau_flat hn hm i u x⟩

theorem plateau_variance {T r : ℝ} (ht : 0 < T) (hp : 0 < ρ) (hr : ρ < 1/2)
    (hs : n*r^2 < ρ^2/2) {i j : Fin n} (hij : i ≠ j) (v : formDomain hn T)
    (hv : ⇑(inclusion hn T v) =ᵐ[maxwellMeasure hn T] (fun x => plateau ρ i x.val)) :
    (maxwellMeasure hn T).real (well r i) / 4 ≤
      BridgeSpectrum.variance (inclusion hn T) (constantMode hn ht) v := by
  haveI := maxwell_probability hn ht
  let L := inclusion hn T
  let a := ⟪unitMass hn ht,L v⟫ / ‖unitMass hn ht‖^2
  rw [BridgeSpectrum.variance,centered,map_sub,map_smul,constant_value]
  let w := L v - a • unitMass hn ht
  have h (k : Fin n) :
      (maxwellMeasure hn T).real (well r k) * ((if k=i then (1:ℝ) else 0)-a)^2 ≤ ‖w‖^2 := by
    refine l2_indicator_lower _ (well_meas hn r k) ?_
    filter_upwards [Lp.coeFn_sub (L v) (a • unitMass hn ht),
      Lp.coeFn_smul a (unitMass hn ht),unitMass_repr hn ht,hv] with x h₁ h₂ h₃ h₄
    intro hx
    unfold w L
    rw [h₁,Pi.sub_apply,h₂,Pi.smul_apply,h₃,smul_eq_mul,mul_one]
    exact congrArg (· - a) (h₄.trans (plateau_value (margin_pos hp hr) i k _
      (well_bright hp hr hs k hx)))
  have h₁ := h i
  have h₂ := h j
  rw [if_pos rfl] at h₁
  rw [if_neg hij.symm,show (maxwellMeasure hn T).real (well r j) =
    (maxwellMeasure hn T).real (well r i) from congrArg ENNReal.toReal (well_mass_eq hn ht _ j i)] at h₂
  change _ ≤ ‖w‖^2
  nlinarith [mul_nonneg (measureReal_nonneg (μ := maxwellMeasure hn T) (s := well r i))
    (sq_nonneg (a-1/2))]

end Roots
end MaxwellNetwork
