import AngularPairs

/-! Smooth separation and a uniform derivative bound on the trial space. -/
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
namespace Cover
variable (A : Cover Q d n ℓ)

def blend (f : Fin n → A.tests) : Coeff n →ₗ[ℝ] A.tests where
  toFun a := ∑ i, a i • f i
  map_add' := by intros; simp [add_smul,Finset.sum_add_distrib]
  map_smul' := by intros; simp [Finset.smul_sum,mul_smul]

theorem blend_val (f : Fin n → A.tests) (a : Coeff n) (x : Coord d) :
    (A.blend f a).val x = ∑ i, a i * (f i).val x := by
  change (A.tests.subtype (∑ i, a i • f i)) x = _
  simp [map_sum,Finset.sum_apply]

theorem blend_fee (f : Fin n → A.tests) (a : Coeff n) (x : Coord d) :
    A.fee (A.blend f a) x ≤ lengthSq a * ∑ i, A.fee (f i) x := by
  have he : fderiv ℝ (A.blend f a).val x = ∑ i, a i • fderiv ℝ (f i).val x := by
    rw [funext (A.blend_val f a)]
    apply HasFDerivAt.fderiv
    exact HasFDerivAt.sum fun i _ =>
      ((f i).property.1.differentiable (by simp) x).hasFDerivAt.const_smul (a i)
  unfold fee
  rw [he,Finset.sum_comm (s := univ) (t := univ) (f := fun i j =>
    (fderiv ℝ (f i).val x (Pi.single j 1))^2),Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [ContinuousLinearMap.sum_apply]
  simp only [ContinuousLinearMap.smul_apply,smul_eq_mul]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

variable [CompactSpace Q] [IsManifold 𝓘(ℝ,Coord d) ∞ Q]
theorem plateau {r : ℝ} (hr : r < ℓ/2) (i : Fin n) :
    ∃ f : A.tests, ∀ j x, dist (A.proj x) (A.proj (A.h j)) < r →
      f.val x = if i = j then 1 else 0 := by
  obtain ⟨s,hs,hu⟩ := exists_between hr
  let c := A.proj (A.h i)
  have hd : Disjoint (Metric.ball c s)ᶜ (Metric.closedBall c r) :=
    Set.disjoint_left.mpr fun _ h h' => h (Metric.closedBall_subset_ball hs h')
  obtain ⟨g,hg,_,h0,h1⟩ := exists_msmooth_zero_iff_one_iff_of_isClosed 𝓘(ℝ,Coord d)
    Metric.isOpen_ball.isClosed_compl Metric.isClosed_closedBall hd
  let f : A.tests := ⟨g ∘ A.proj,contMDiff_iff_contDiff.mp (hg.comp A.smooth),
    fun _ _ h => congrArg g h⟩
  refine ⟨f,?_⟩
  intro j x hx
  change g (A.proj x) = _
  split_ifs with h
  · subst j; exact (h1 _).mp (Metric.mem_closedBall.mpr hx.le)
  apply (h0 _).mp
  intro hz
  have h' : dist (A.proj x) (A.proj (A.h i)) < s := Metric.mem_ball.mp hz
  have k := dist_triangle_left (A.proj (A.h i)) (A.proj (A.h j)) (A.proj x)
  rw [A.equidist i j h] at k
  linarith [dist_comm (A.proj x) (A.proj (A.h i)),dist_comm (A.proj x) (A.proj (A.h j))]

theorem cutoffs {r : ℝ} (hr : r < ℓ/2) :
    ∃ (B : ℝ) (U : Coeff n →ₗ[ℝ] A.tests), 0 < B ∧
    (∀ a x, A.fee (U a) x ≤ lengthSq a * B) ∧
    ∀ a i x, dist (A.proj x) (A.proj (A.h i)) < r →
      (U a).val x = a i ∧ A.fee (U a) x = 0 := by
  choose f hf using A.plateau hr
  obtain ⟨C,hC⟩ := A.bounded (g:=fun x => ∑ i, A.fee (f i) x)
    (continuous_finset_sum _ fun _ _ => A.fee_cont _)
    (fun _ _ h => sum_congr rfl fun _ _ => A.fee_deck _ _ _ h)
  refine ⟨max C 1,A.blend f,lt_of_lt_of_le one_pos (le_max_right _ _),?_,?_⟩
  · intro a x
    exact (A.blend_fee f a x).trans (mul_le_mul_of_nonneg_left
      ((le_trans (le_abs_self _) (hC x)).trans (le_max_left _ _)) (sum_nonneg fun _ _ => sq_nonneg _))
  intro a i x hx
  have h (y) (hy : dist (A.proj y) (A.proj (A.h i)) < r) : (A.blend f a).val y = a i := by
    rw [A.blend_val]
    simp [fun k => hf k i y hy]
  have eq : (A.blend f a).val =ᶠ[𝓝 x] (fun _ => a i) :=
    ((A.smooth.continuous.dist continuous_const).continuousAt.eventually
      (gt_mem_nhds hx)).mono fun y hy => h y hy
  exact ⟨h x hx,by simp [fee,eq.fderiv_eq]⟩

end Cover
end Angular
end MaxwellNetwork.Roots
