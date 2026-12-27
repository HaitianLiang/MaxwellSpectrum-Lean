import DiffBias

/-! Three estimates involving only integrals of smooth functions. The upper bound uses a single well and a single smooth test. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


open scoped RealInnerProductSpace

variable (hn : 3 ≤ n) {T : ℝ} (ht : 0 < T) (r δ b : ℝ)

def secondMoment (T : ℝ) (f : Full n → ℝ) :=
  ∫ z, (f z.val)^2 ∂maxwellMeasure hn T

def scores (T : ℝ) (r : ℝ) (f : Full n → ℝ) : Vertices n :=
  (WithLp.equiv 2 _).symm fun i =>
    (∫ z in well r i, f z.val ∂maxwellMeasure hn T) / √((maxwellMeasure hn T).real (well r i))

/-- The remaining analytic hypotheses, stated without graph-domain variables,
eigenvalues, or a choice of comparison maps. -/
structure SmoothBounds (T : ℝ) (r δ b : ℝ) : Prop where
  radius : 0 < r
  disjoint : r ≤ 1/4
  small : 0 ≤ δ
  loss : 0 < b
  localize : ∀ f, testClass f → secondMoment hn T f - ‖scores hn T r f‖^2 ≤
    δ^2 * secondMoment hn T f + b * physicalEnergy hn T f
  lower : ∀ f, testClass f → completeForm n (conductanceScale hn T) (scores hn T r f) ≤
    (1+δ) * physicalEnergy hn T f
  upper : ∃ f, testClass f ∧
    secondMoment hn T f - 2 * scores hn T r f (originIndex hn) + 1 ≤ δ^2 ∧
    physicalEnergy hn T f ≤ (1+δ) * conductanceScale hn T * ((n:ℝ)-1)

theorem norm_raw (i : Fin n) :
    ‖rawWell hn ht r i‖ = √((maxwellMeasure hn T).real (well r i)) := by
  haveI := maxwell_probability hn ht
  have h : ‖rawWell hn ht r i‖^2 = (maxwellMeasure hn T).real (well r i) := by
    rw [← real_inner_self_eq_norm_sq]
    change ⟪Pair.ind _ (well_meas hn r i),Pair.ind _ (well_meas hn r i)⟫ = _
    rw [Pair.ind_pair,inter_self]
  rw [← h,Real.sqrt_sq (norm_nonneg _)]

theorem scores_eq {v : Jet hn T} {f : Full n → ℝ}
    (hv : ∀ j, ∀ᵐ x ∂maxwellMeasure hn T, v j x = component hn f x j) :
    scoreMap hn ht r v = scores hn T r f := by
  apply PiLp.ext
  intro i
  have h : ⇑(v none) =ᵐ[maxwellMeasure hn T] (fun x => f x.val) := hv none
  change wellCoordinates hn ht r (v none) i = _
  rw [coordinates_mean,norm_raw,integral_congr_ae (ae_restrict_of_ae h)]
  exact (div_eq_inv_mul _ _).symm

theorem moment_eq {v : Jet hn T} {f : Full n → ℝ}
    (hv : ∀ j, ∀ᵐ x ∂maxwellMeasure hn T, v j x = component hn f x j) :
    ‖valueMap hn T v‖^2 = secondMoment hn T f := by
  rw [value_apply,Pair.l2_square]
  exact integral_congr_ae ((hv none).mono fun _ hx => congrArg (fun z : ℝ => z^2) hx)

variable {r δ b}
theorem scalar_candidate (ht : 0 < T) (h : SmoothBounds hn T r δ b) :
    (candidates hn ht r δ ((1+δ)*conductanceScale hn T*((n:ℝ)-1)) (originIndex hn)).Nonempty := by
  obtain ⟨f,hf,hc,hu⟩ := h.upper
  obtain ⟨v,hv⟩ := core_representative hn ht hf
  obtain ⟨x,hx,he⟩ := relaxed_core hn (v := v) ⟨f,hf,hv⟩
  rw [test_energy hn hv] at he
  refine ⟨x,?_,he.trans hu⟩
  apply le_of_sq_le_sq _ h.small
  rw [norm_sub_sq_real,hx,unitWell_norm hn ht h.radius,one_pow,moment_eq hn hv,
    ← coordinates_apply]
  change secondMoment hn T f - 2 * scoreMap hn ht r v (originIndex hn) + 1 ≤ _
  rwa [scores_eq hn ht r hv]

end Roots
end MaxwellNetwork
