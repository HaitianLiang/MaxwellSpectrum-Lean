import AngularTail
import ObservedBand
/-! The hypotheses of the reduction, expressed in the graph Hilbert norm.
The mixture is summed rather than averaged, so K absorbs the fixed n.
The symmetry transports each standardized Gaussian sample before integration. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal RealInnerProductSpace
namespace MaxwellNetwork.Roots
open BridgeSpectrum
variable {n : ℕ}
namespace Angular
variable {d : ℕ}
open scoped Manifold ContDiff
variable {Q : Type*} [MetricSpace Q] [ChartedSpace (Coord d) Q] {ℓ T : ℝ}
variable {D H : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {L : D →L[ℝ] H}
  {K : ℝ} {A : Cover Q d n ℓ}

structure Averaging (A : Cover Q d n ℓ) (L : D →L[ℝ] H) (T K : ℝ) where
  incl : Function.Injective L
  pos : ∀ x, 0 ≤ energy L x
  one : D
  unit : ‖L one‖ = 1
  ground : energy L one = 0
  lift : A.tests →ₗ[ℝ] D
  lower : ∀ g, A.mass T g ≤ K*‖L (lift g)‖^2
  upper : ∀ g, ‖L (lift g)‖^2 ≤ K*A.mass T g
  recover : ∀ g, energy L (lift g) ≤ K*A.cost T g
  core : Submodule ℝ D
  dense : DenseRange core.subtypeL
  avg : core →ₗ[ℝ] A.tests
  control : ∀ x : core, ‖L x.val - L (lift (avg x))‖^2 + A.cost T (avg x) ≤ K*energy L x.val
  action : ∀ i j k l : Fin n, i ≠ j → k ≠ l →
    ∃ (σ : Equiv.Perm (Fin n)) (U : D ≃ₗᵢ[ℝ] D), σ i = k ∧ σ j = l ∧
      (∀ x y, ⟪L (U x),L (U y)⟫ = ⟪L x,L y⟫) ∧
      ∀ x : core, ∃ y : core, y.val = U x.val ∧ ∀ p,
        ∃ ρ : Coord d → Coord d, MeasurePreserving ρ (vectorLaw d) (vectorLaw d) ∧
          ∀ z, (avg y).val (A.sample T (σ p) (ρ z)) = (avg x).val (A.sample T p z)
namespace Averaging
open Cover
variable (V : Averaging A L T K)

omit [InnerProductSpace ℝ H] in
theorem split_norm (x y : H) : ‖x‖^2 ≤ 2*‖x-y‖^2 + 2*‖y‖^2 := by
  have h : ‖x‖ ≤ ‖x-y‖ + ‖y‖ := by linarith [norm_sub_norm_le x y]
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) h 2,sq_nonneg (‖x-y‖-‖y‖)]

theorem controls (x : V.core) :
    ‖L x.val-L (V.lift (V.avg x))‖^2 ≤ K*energy L x.val ∧
    A.cost T (V.avg x) ≤ K*energy L x.val := by
  have h0 : 0 ≤ A.cost T (V.avg x) := sum_nonneg fun _ _ => A.grad0 _ _
  constructor <;> linarith [V.control x,sq_nonneg ‖L x.val-L (V.lift (V.avg x))‖]

theorem extend (hk : 1 ≤ K) :
    ∃ P : D →L[ℝ] Coeff n, ∀ x : V.core, P x.val = A.means T (V.avg x) := by
  have hk' : 0 < K := by linarith
  let J := (A.means T).comp V.avg
  let c := K*(2*K+2)
  have hc : 0 < c := by unfold c; positivity
  have bounded (x : V.core) : ‖J x‖ ≤ √c*‖x‖ := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    rw [Real.norm_eq_abs]
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,mul_pow,Real.sq_sqrt hc.le]
    apply (A.jensen (V.avg x) i).trans
    apply (single_le_sum (f:=A.square T (V.avg x)) (fun _ _ => A.sq0 _ _) (mem_univ i)).trans
    apply (V.lower _).trans
    unfold c
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hk'.le
    have ht := split_norm (L (V.lift (V.avg x))) (L x.val)
    rw [norm_sub_rev] at ht
    have he := (V.controls x).1
    have h0 := V.pos x.val
    unfold energy at h0 he
    change _ ≤ (2*K+2)*‖x.val‖^2
    nlinarith [mul_nonneg hk'.le (sq_nonneg ‖L x.val‖)]
  let P := J.mkContinuous _ bounded
  exact ⟨P.extend V.core.subtypeL V.dense isometry_subtype_coe.isUniformInducing,
    fun x => P.extend_eq _ _ _ x⟩

theorem equivariant (P : D →L[ℝ] Coeff n)
    (hP : ∀ x : V.core, P x.val = A.means T (V.avg x)) : DoubleAction L P := by
  intro i j k l hij hkl
  obtain ⟨σ,U,hi,hj,hm,h⟩ := V.action i j k l hij hkl
  refine ⟨σ,U,hi,hj,hm,?_⟩
  intro x
  refine V.dense.induction_on x (p:=fun x => P (U x) = permuteObs σ (P x))
    (isClosed_eq (by fun_prop) ((permuteObs σ).continuous_of_finiteDimensional.comp P.continuous)) ?_
  intro z
  obtain ⟨y,hy,hρ⟩ := h z
  change P (U z.val) = permuteObs σ (P z.val)
  rw [← hy,hP,hP]
  ext a
  obtain ⟨p,rfl⟩ := σ.surjective a
  change A.means T (V.avg y) (σ p) = A.means T (V.avg z) (σ.symm (σ p))
  rw [σ.symm_apply_apply]
  obtain ⟨ρ,hρ',he⟩ := hρ p
  let g := fun x => (V.avg y).val (A.sample T (σ p) x)
  have hg : Continuous g := (V.avg y).property.1.continuous.comp (A.sample_cont _)
  have h' := integral_map (μ:=vectorLaw d) hρ'.measurable.aemeasurable hg.aestronglyMeasurable
  rw [hρ'.map_eq] at h'
  change (∫ x, g x ∂vectorLaw d) = _
  rw [h']
  exact integral_congr_ae (ae_of_all _ he)
end Averaging
end Angular
end MaxwellNetwork.Roots
