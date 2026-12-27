import ItoStep

/-! Square integrability on the independent product and the exact two-mesh error identity. -/
noncomputable section
open Filter Real Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal
namespace BridgeSpectrum
namespace Vision
namespace Lift
namespace Sew
namespace SpatialIto

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

structure Input (Ω : Type*) [MeasurableSpace Ω] where
  F : Ω → ℝ → ℝ
  joint : Measurable (Function.uncurry F)
  cont : ∀ ω, Continuous (F ω)
  C : ℝ
  bound : ∀ ω s, |F ω s| ≤ C

variable (A : Wiener μ) (H : Input Ω)

def approx (n : ℕ) (p : Ω × Ω) := left n (H.F p.1) (A.W p.2)
def det (n : ℕ) (p : Ω × ℝ) := coeff n (H.F p.1) p.2

theorem approx_meas (n : ℕ) : Measurable (approx A H n) :=
  left_meas (f := fun p : Ω × Ω => H.F p.1) (w := fun p => A.W p.2) n
    (fun _ => H.joint.comp (measurable_fst.prodMk measurable_const))
    (fun _ => A.joint.comp (measurable_snd.prodMk measurable_const))

theorem det_meas (n : ℕ) : Measurable (det H n) :=
  left_meas (f := fun p : Ω × ℝ => H.F p.1) (w := fun p => atom p.2) n
    (fun _ => H.joint.comp (measurable_fst.prodMk measurable_const))
    (fun s => (atom_meas s).comp measurable_snd)

abbrev clockLaw : Measure ℝ := volume.restrict unitTime

theorem det_bound (n : ℕ) (p : Ω × ℝ) : ‖det H n p ^ 2‖ ≤ H.C ^ 2 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact sq_le_sq.mpr ((coeff_bound (H.bound _) _ _).trans (le_abs_self _))

variable [IsProbabilityMeasure μ]

theorem det_mem (n : ℕ) : MemLp (det H n) 2 (μ.prod clockLaw) := by
  rw [memLp_two_iff_integrable_sq (det_meas H n).aestronglyMeasurable]
  exact (integrable_const _).mono' ((det_meas H n).pow_const 2).aestronglyMeasurable
    (Eventually.of_forall (det_bound H n))

theorem approx_mem (n : ℕ) : MemLp (approx A H n) 2 (μ.prod μ) := by
  rw [memLp_two_iff_integrable_sq (approx_meas A H n).aestronglyMeasurable,
    integrable_prod_iff ((approx_meas A H n).pow_const 2).aestronglyMeasurable]
  refine ⟨Eventually.of_forall (fun ω => (row_iso A (left_row n (H.F ω))).1),?_⟩
  have hg := (det_mem (μ := μ) H n).integrable_sq.integral_prod_left
  convert hg using 1
  funext ω
  simp only [Real.norm_eq_abs,abs_pow, sq_abs]
  exact (row_iso A (left_row n (H.F ω))).2

def mesh (n : ℕ) : Lp ℝ 2 (μ.prod μ) := (approx_mem A H n).toLp (approx A H n)

theorem mesh_eq (n : ℕ) : ⇑(mesh A H n) =ᵐ[μ.prod μ] approx A H n :=
  (approx_mem A H n).coeFn_toLp

theorem mesh_error (n m : ℕ) :
    dist (mesh A H n) (mesh A H m) ^ 2 =
    ∫ p, (det H n p - det H m p)^2 ∂μ.prod clockLaw := by
  rw [dist_eq_norm,Pair.l2_square]
  have h : (∫ z, ((mesh A H n - mesh A H m) z)^2 ∂μ.prod μ) =
      ∫ z, (approx A H n z - approx A H m z)^2 ∂μ.prod μ := by
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (mesh A H n) (mesh A H m),mesh_eq A H n,mesh_eq A H m]
      with z e en em
    simp only [e,Pi.sub_apply,en,em]
  rw [h]
  erw [integral_prod _ ((approx_mem A H n).sub (approx_mem A H m)).integrable_sq,
    integral_prod _ ((det_mem H n).sub (det_mem H m)).integrable_sq]
  exact integral_congr_ae (Eventually.of_forall fun ω =>
    (row_iso A ((left_row n (H.F ω)).sub (left_row m (H.F ω)))).2)

end SpatialIto
end Sew
end Lift
end Vision
end BridgeSpectrum
