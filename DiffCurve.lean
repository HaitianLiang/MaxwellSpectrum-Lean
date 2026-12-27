import DiffConclusion

/-! The actual horizontal curves on the quotient, and their transformation rule including the rotating spatial frame. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree


abbrev Dir (n : ℕ) := Sum (Fin n) (Fin n)
abbrev Slot (n : ℕ) := Option (Dir n)

def dirPerm (σ : Perm n) : Equiv.Perm (Dir n) := Equiv.sumCongr σ.symm σ.symm
def slotPerm (σ : Perm n) : Equiv.Perm (Slot n) := Equiv.optionCongr (dirPerm σ)

def runField (x : Cover n) (s : ℝ) : Dir n → Cover n
  | .inl i => (x.1 + s • ray i,x.2)
  | .inr i => (x.1,x.2 + s • field (0,axis i) x.1)

theorem run_respects {x y : Cover n} (he : quotientPoint x = quotientPoint y)
    (s : ℝ) (u : Dir n) :
    quotientPoint (runField x s u) = quotientPoint (runField y s u) := by
  obtain ⟨k,rfl⟩ := same_lift he
  cases u with
  | inl i =>
    exact Prod.ext (by
      change project (y.1 + shift k + s • ray i) = project (y.1 + s • ray i)
      rw [add_right_comm,shift_project]) rfl
  | inr i =>
    have hh : field (0,axis i) (y.1 + shift k) = field (0,axis i) y.1 := by
      funext j
      have h : 2*π*(y.1 + shift k) j = 2*π*y.1 j + (k.val j:ℝ)*(2*π) := by
        simp only [Pi.add_apply,shift,embed]
        ring
      simp only [field,h,cos_add_int_mul_two_pi,sin_add_int_mul_two_pi]
    exact Prod.ext (shift_project _ _) (congrArg (fun f => y.2 + s • f) hh)

theorem field_perm (σ : Perm n) (y : Coord n) (i : Fin n) :
    reindex σ (field (0,axis i) y) = field (0,axis (σ.symm i)) (reindex σ y) := by
  funext j
  simp only [reindex,Function.comp_apply,field,axis,Equiv.eq_symm_apply]

theorem run_perm (σ : Perm n) (x : Cover n) (s : ℝ) (u : Dir n) :
    coverPerm σ (runField x s u) = runField (coverPerm σ x) s (dirPerm σ u) := by
  cases u with
  | inl i =>
    change (reindex σ x.1 + s • reindex σ (ray i), reindex σ x.2) =
      (reindex σ x.1 + s • ray (σ.symm i), reindex σ x.2)
    rw [ray_perm]
  | inr i =>
    change (reindex σ x.1, reindex σ x.2 + s • reindex σ (field (0,axis i) x.1)) =
      (reindex σ x.1, reindex σ x.2 + s • field (0,axis (σ.symm i)) (reindex σ x.1))
    rw [field_perm]

def curve (hn : 3 ≤ n) (x : State n) (u : Dir n) (s : ℝ) :=
  quotientPoint (runField (liftState hn x.val) s u)

theorem curve_perm (hn : 3 ≤ n) (σ : Perm n) (x : State n) (u : Dir n) (s : ℝ) :
    fullPerm hn σ (curve hn x u s) = curve hn (relabel hn σ x) (dirPerm σ u) s := by
  rw [curve,full_project,run_perm,curve]
  exact run_respects (liftState_spec hn (relabel hn σ x).val).symm _ _

def component (hn : 3 ≤ n) (f : Full n → ℝ) (x : State n) : Slot n → ℝ
  | none => f x.val
  | some u => deriv (fun s => f (curve hn x u s)) 0

theorem component_perm (hn : 3 ≤ n) (σ : Perm n) (f : Full n → ℝ) (x : State n) (j : Slot n) :
    component hn (f ∘ fullPerm hn σ) x j = component hn f (relabel hn σ x) (slotPerm σ j) := by
  cases j with
  | none => rfl
  | some u =>
    change deriv (fun s => f (fullPerm hn σ (curve hn x u s))) 0 =
      deriv (fun s => f (curve hn (relabel hn σ x) (dirPerm σ u) s)) 0
    simp only [curve_perm]

end Roots
end MaxwellNetwork
