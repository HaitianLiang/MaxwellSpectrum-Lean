import RootLimit

/-! Uniform perturbation estimates on all trial spaces for matrix forms in graph coordinates. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open BridgeSpectrum

variable {k : ℕ} {F G : Vertices n → ℝ}

theorem compare_level {e : ℝ} (he : 0 ≤ e) (hg : (bounds LinearMap.id G k).Nonempty)
    (h : ∀ x, F x ≤ G x + e * ‖x‖^2) :
    level LinearMap.id F k ≤ level LinearMap.id G k + e := by
  apply (sub_le_iff_le_add).mp
  apply le_csInf hg
  rintro r ⟨hr,U,hU,hu⟩
  apply (sub_le_iff_le_add).mpr
  apply level_le
  refine ⟨add_nonneg hr he,U,hU,fun x => ?_⟩
  rw [add_mul]
  exact (h _).trans (add_le_add (hu x) le_rfl)

theorem scale_graph {m : ℕ} {M N : Graph n m} {c : ℝ} (hc : 0 < c)
    (h : ∀ x, M.q x = c*N.q x) (hk : k ≤ n) : M.gamma k = c * N.gamma k := by
  apply le_antisymm
  · apply (div_le_iff₀' hc).mp
    apply le_csInf ⟨_,N.trial hk⟩
    rintro r ⟨hr,U,hi,hu⟩
    apply (div_le_iff₀' hc).mpr
    apply level_le
    refine ⟨by positivity,U,hi,fun x => ?_⟩
    rw [h,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hu x) hc.le
  apply le_csInf ⟨_,M.trial hk⟩
  rintro r ⟨hr,U,hi,hu⟩
  apply (le_div_iff₀' hc).mp
  apply level_le
  refine ⟨by positivity,U,hi,fun x => ?_⟩
  rw [div_mul_eq_mul_div,le_div_iff₀' hc,← h]
  exact hu x

def kernelForm (a b : Fin n → Fin n → ℝ) (x : Vertices n) :=
  ∑ i, ∑ j, x i * (a i j * x i - b i j * x j)

def coeffError (a b a' b' : Fin n → Fin n → ℝ) :=
  ∑ i, ∑ j, (|a i j-a' i j| + |b i j-b' i j|)

theorem coord_bound (x : Vertices n) (i : Fin n) : |x i| ≤ ‖x‖ := by
  have h := single_le_sum (f := fun k => (x k)^2)
    (fun k _ => sq_nonneg _) (mem_univ i)
  have he : ‖x‖^2 = ∑ k, (x k)^2 := by simp [PiLp.norm_sq_eq_of_L2,Real.norm_eq_abs]
  rw [← he] at h
  exact (sq_le_sq.mp h).trans (by rw [abs_of_nonneg (norm_nonneg _)])

theorem perturb (a b a' b' : Fin n → Fin n → ℝ) (x : Vertices n) :
    kernelForm a b x ≤ kernelForm a' b' x + coeffError a b a' b' * ‖x‖^2 := by
  rw [← sub_le_iff_le_add']
  simp only [kernelForm,coeffError,sum_mul,← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  rw [show x i * (a i j * x i - b i j * x j) - x i * (a' i j * x i - b' i j * x j) =
    (a i j-a' i j)*x i*x i - (b i j-b' i j)*x i*x j by ring]
  refine (le_abs_self _).trans ((abs_sub _ _).trans ?_)
  rw [abs_mul,abs_mul,abs_mul,abs_mul,add_mul,sq,← mul_assoc,← mul_assoc]
  gcongr <;> exact coord_bound _ _

theorem perturb_level (a b a' b' : Fin n → Fin n → ℝ) (h : (bounds LinearMap.id (kernelForm a b) k).Nonempty)
    (h' : (bounds LinearMap.id (kernelForm a' b') k).Nonempty) :
    |level LinearMap.id (kernelForm a b) k - level LinearMap.id (kernelForm a' b') k| ≤
      coeffError a b a' b' := by
  have hn : 0 ≤ coeffError a b a' b' := sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity
  have h₁ := compare_level hn h' (perturb a b a' b')
  have h₂ := compare_level hn h (F := kernelForm a' b') (fun x => by
    simpa only [coeffError,abs_sub_comm (a' _ _) (a _ _),abs_sub_comm (b' _ _) (b _ _)] using
      perturb a' b' a b x)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end Roots
end MaxwellNetwork
