import DiffStable

/-! The normalized well indicators are an orthonormal system. The comparison maps J and P are fixed concretely. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


open scoped RealInnerProductSpace

variable (hn : 3 ≤ n) {T r : ℝ} (ht : 0 < T) (hr : 0 < r) (hs : r ≤ 1/4)

theorem raw_integral (r : ℝ) (i : Fin n) (f : Physical hn T) :
    ⟪rawWell hn ht r i,f⟫ = ∫ x in well r i, f x ∂maxwellMeasure hn T := by
  haveI := maxwell_probability hn ht
  exact L2.inner_indicatorConstLp_one (well_meas hn r i) (measure_ne_top _ _) f

include hr hs in
theorem wells_orthonormal : Orthonormal ℝ (unitWell hn ht r) := by
  refine ⟨unitWell_norm hn ht hr,?_⟩
  intro i j hij
  haveI := maxwell_probability hn ht
  have he : ⇑(rawWell hn ht r j) =ᵐ[maxwellMeasure hn T] (well r j).indicator (fun _ => (1:ℝ)) :=
    indicatorConstLp_coeFn
  have hz : (∫ x in well r i, (rawWell hn ht r j) x ∂maxwellMeasure hn T) = 0 := by
    refine Eq.trans ?_ (integral_zero (μ := (maxwellMeasure hn T).restrict (well r i)) (G := ℝ))
    apply setIntegral_congr_ae (well_meas hn r i)
    filter_upwards [he] with x hx
    intro hi
    rw [hx,Set.indicator_of_not_mem (Set.disjoint_left.mp (disjoint_wells hs hij) hi)]
  rw [unitWell,unitWell,real_inner_smul_left,real_inner_smul_right,raw_integral,hz,mul_zero,mul_zero]

def synthesis {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (v : Fin n → H) : Vertices n →ₗ[ℝ] H where
  toFun a := ∑ i, a i • v i
  map_add' a b := by simp [add_smul,sum_add_distrib]
  map_smul' a b := by simp [mul_smul,Finset.smul_sum]

theorem synthesis_iso {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {v : Fin n → H} (hv : Orthonormal ℝ v) (a : Vertices n) :
    ‖synthesis v a‖ = ‖a‖ := by
  have he : ‖synthesis v a‖^2 = ‖a‖^2 := by
    rw [← real_inner_self_eq_norm_sq,PiLp.norm_sq_eq_of_L2]
    change ⟪∑ i, a i • v i,∑ i, a i • v i⟫ = _
    rw [sum_inner]
    apply sum_congr rfl
    intro i _
    rw [real_inner_smul_left,hv.inner_right_fintype,Real.norm_eq_abs,sq_abs,sq]
  nlinarith [norm_nonneg (synthesis v a),norm_nonneg a]

def wellEmbedding (hr : 0 < r) (hs : r ≤ 1/4) : Vertices n →ₗᵢ[ℝ] Physical hn T :=
  ⟨synthesis (unitWell hn ht r),synthesis_iso (wells_orthonormal hn ht hr hs)⟩

def wellCoordinates (r : ℝ) : Physical hn T →L[ℝ] Vertices n :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (fun i => innerSL ℝ (unitWell hn ht r i)))

theorem coordinates_apply (r : ℝ) (f : Physical hn T) (i : Fin n) :
    wellCoordinates hn ht r f i = ⟪f,unitWell hn ht r i⟫ :=
  real_inner_comm f (unitWell hn ht r i)

theorem coordinates_mean (r : ℝ) (f : Physical hn T) (i : Fin n) :
    wellCoordinates hn ht r f i =
      ‖rawWell hn ht r i‖⁻¹ * (∫ x in well r i, f x ∂maxwellMeasure hn T) := by
  rw [coordinates_apply,real_inner_comm,unitWell,real_inner_smul_left,raw_integral]

end Roots
end MaxwellNetwork
