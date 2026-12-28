import Observation

/-! A two-transitive action has a two-dimensional commutant on observations. -/
noncomputable section
open Filter Finset
open scoped Topology RealInnerProductSpace
namespace BridgeSpectrum
open MaxwellNetwork.Roots
variable {n : ℕ} {D H : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {L : D →L[ℝ] H}
  {b r s : ℝ}


def permuteObs (σ : Equiv.Perm (Fin n)) : Coeff n →ₗ[ℝ] Coeff n where
  toFun x := x ∘ σ.symm
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def DoubleAction (L : D →L[ℝ] H) (P : D →L[ℝ] Coeff n) : Prop :=
  ∀ i j k l : Fin n, i ≠ j → k ≠ l →
    ∃ (σ : Equiv.Perm (Fin n)) (U : D ≃ₗᵢ[ℝ] D), σ i = k ∧ σ j = l ∧
      (∀ x y, ⟪L (U x),L (U y)⟫ = ⟪L x,L y⟫) ∧
      (∀ x, P (U x) = permuteObs σ (P x))

namespace Observation
variable (C : Observation L (Coeff n) b) (F : Modes L s n) (hs : s ≤ 1/(4*b))
include hs in
theorem bij : Function.Bijective (C.P.toLinearMap.comp (combine F.v)) := by
  have h : Function.Injective (C.P.toLinearMap.comp (combine F.v)) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    exact combine_inj F.orth ((C.within hs (F.cap_sum x) hx).trans (map_zero _).symm)
  exact ⟨h,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp h⟩

def coords (h : s ≤ 1/(4*b)) : Coeff n ≃ₗ[ℝ] Coeff n :=
  LinearEquiv.ofBijective _ (C.bij F h)

def weighted (v : Fin n → Coeff n) : Coeff n →ₗ[ℝ] Coeff n where
  toFun a := ∑ i, a i • v i
  map_add' := by intros; simp [add_smul,Finset.sum_add_distrib]
  map_smul' := by intros; simp [Finset.smul_sum,mul_smul]

def matrix (h : s ≤ 1/(4*b)) : Coeff n →ₗ[ℝ] Coeff n :=
  (weighted (fun j : Fin n => lowValue L j.val • C.P (F.v j))).comp (C.coords F h).symm.toLinearMap

include C in
theorem high {x : D} (hx : x ∈ rest L F.v) (hne : x ≠ 0)
    (h : s ≤ 1/(4*b)) : 1/(4*b)*‖L x‖^2 < energy L x :=
  exclusion F C h (by simp [Coeff]) hx hne

theorem apply_matrix {x : D} (hr : r ≤ 1/(4*b)) (hx : WeakMode L r x) :
    C.matrix F hs (C.P x) = r • C.P x := by
  have eq : combine F.v (F.coeff (L x)) = x := by
    apply C.incl
    rw [← F.proj_eq]
    exact F.exhaustion (fun _ ha hn => C.high F ha hn hs) hx hr
  have hu : (C.coords F hs).symm (C.P x) = F.coeff (L x) := by
    apply (C.coords F hs).injective
    rw [LinearEquiv.apply_symm_apply]
    change C.P x = C.P (combine F.v (F.coeff (L x)))
    rw [eq]
  change (weighted _) ((C.coords F hs).symm (C.P x)) = _
  rw [hu]
  have hh := congrArg (fun t => r • C.P t) eq
  refine Eq.trans ?_ hh
  change ∑ j, F.coeff (L x) j • (lowValue L j.val • C.P (F.v j)) =
    r • C.P (∑ j, F.coeff (L x) j • F.v j)
  rw [map_sum,Finset.smul_sum]
  apply sum_congr rfl
  intro j _
  by_cases h : lowValue L j.val = r
  · rw [map_smul,h,smul_comm]
  · have hz : F.coeff (L x) j = 0 := (orthogonal_mode (F.eigen j) hx h).1
    simp [hz]

theorem commutes (σ : Equiv.Perm (Fin n)) (U : D ≃ₗᵢ[ℝ] D)
    (hi : ∀ x y, ⟪L (U x),L (U y)⟫ = ⟪L x,L y⟫)
    (hp : ∀ x, C.P (U x) = permuteObs σ (C.P x)) (a : Coeff n) :
    C.matrix F hs (permuteObs σ a) = permuteObs σ (C.matrix F hs a) := by
  obtain ⟨u,rfl⟩ := (C.bij F hs).2 a
  change C.matrix F hs (permuteObs σ (C.P (∑ i, u i • F.v i))) =
    permuteObs σ (C.matrix F hs (C.P (∑ i, u i • F.v i)))
  simp only [map_sum,map_smul]
  apply sum_congr rfl
  intro i _
  have he : WeakMode L (lowValue L i.val) (U (F.v i)) := by
    intro y
    obtain ⟨z,rfl⟩ := U.surjective y
    rw [U.inner_map_map,hi,F.eigen i]
  have hu := (F.cap i).trans hs
  rw [C.apply_matrix F hs hu (F.eigen i),map_smul,← hp,C.apply_matrix F hs hu he]

theorem diagonal (hn : 2 ≤ n) (ha : DoubleAction L C.P) :
    ∃ d o : ℝ, ∀ (w : Coeff n) i, C.matrix F hs w i = (d-o) * w i + o * ∑ j, w j := by
  let M := C.matrix F hs
  let e (i : Fin n) : Coeff n := Pi.single i 1
  let p : Fin n := ⟨0,by omega⟩
  let q : Fin n := ⟨1,by omega⟩
  have hpq : p ≠ q := by simp [p,q]
  have mov (i j : Fin n) (h : i ≠ j) : M (e i) i = M (e p) p ∧ M (e i) j = M (e p) q := by
    obtain ⟨σ,U,hp,hq,hi,hu⟩ := ha p q i j hpq h
    have he : permuteObs σ (e p) = e i := by
      ext k
      change e p (σ.symm k) = e i k
      simp [e,Pi.single_apply,Equiv.symm_apply_eq,hp]
    have Hm : M (e i) = M (e p) ∘ σ.symm := by
      rw [← he]
      exact C.commutes F hs σ U hi hu (e p)
    rw [Hm,← hp,← hq]
    simp
  refine ⟨M (e p) p,M (e p) q,?_⟩
  intro w i
  have dec : ∑ j, w j • e j = w := by
    ext k
    simp [Finset.sum_apply,e,Pi.single_apply]
  have hd : M (e i) i = M (e p) p := by
    by_cases h : i = p
    · rw [h]
    exact (mov i p h).1
  calc
    M w i = M (∑ j, w j • e j) i := by rw [dec]
    _ = ∑ j, ((if i = j then (M (e p) p-M (e p) q) * w j else 0) + M (e p) q * w j) := by
      rw [map_sum,Finset.sum_apply]
      apply sum_congr rfl
      intro j _
      rw [map_smul,Pi.smul_apply,smul_eq_mul]
      split_ifs with h
      · subst j; rw [hd]; ring
      · rw [(mov j i (Ne.symm h)).2]; ring
    _ = _ := by rw [Finset.sum_add_distrib,← Finset.mul_sum]; simp
end Observation
end BridgeSpectrum
