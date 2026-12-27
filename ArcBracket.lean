import ArcFrame

/-! The mixed second derivatives cancel on the lifted test function. This identity uses the actual rotating frame. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


open scoped ContDiff
variable {f : Full n → ℝ}

theorem arc_run_zero (x : Cover n) (u : Dir n) : runField x 0 u = x := by simp [run_line]

theorem arc_line_deriv (x : Cover n) (u : Dir n) :
    HasDerivAt (fun s => runField x s u) (tangent x u) 0 := by
  simp only [run_line]
  simpa using (((hasDerivAt_id' (0:ℝ)).smul_const (tangent x u)).const_add x)

theorem arc_DD (hn : 3 ≤ n) (hf : testClass f) (x : Cover n) (u v : Dir n) {Z : Cover n}
    (hd : HasDerivAt (fun s => tangent (runField x s u) v) Z 0) :
    arcD hn u (arcD hn v f) (quotientPoint x) =
      fderiv ℝ (fderiv ℝ (f ∘ quotientPoint)) x (tangent x u) (tangent x v) +
      fderiv ℝ (f ∘ quotientPoint) x Z := by
  have hh := ((hf.1.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt
  have he := ((hh.comp_hasDerivAt_of_eq 0 (arc_line_deriv x u) (arc_run_zero x u).symm).clm_apply hd).deriv
  rw [arcD]
  simp only [arc_flow_lift,arc_D_lift hn hf]
  simpa only [Function.comp_def,arc_run_zero] using he

def arcY (f : Full n → ℝ) (x : Cover n) (i : Fin n) :=
  fderiv ℝ (f ∘ quotientPoint) x (arcNormal x i)

theorem arc_bracket (hn : 3 ≤ n) (hf : testClass f) (x : Cover n) (i : Fin n) :
    arcD hn (.inl i) (arcD hn (.inr i) f) (quotientPoint x) -
    arcD hn (.inr i) (arcD hn (.inl i) f) (quotientPoint x) = arcOmega n*arcY f x i := by
  have he : IsSymmSndFDerivAt ℝ (f ∘ quotientPoint) x :=
    hf.1.contDiffAt.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
  have hd : HasDerivAt (fun s => tangent (runField x s (.inr i)) (.inl i)) 0 0 :=
    hasDerivAt_const (0:ℝ) (ray i,(0 : Space n))
  rw [arc_DD hn hf x _ _ (arc_deriv_normal x i),arc_DD hn hf x _ _ hd,
    he (tangent x (.inl i)) (tangent x (.inr i)),map_zero,add_zero,
    add_sub_cancel_left,map_smul,smul_eq_mul]
  rfl

theorem arc_resolve_deriv (hn : 3 ≤ n) (hf : testClass f) (x : Cover n) :
    (∑ i, (arcA x i * arcD hn (.inr i) f (quotientPoint x) + arcB x i * arcY f x i)) =
      fderiv ℝ (f ∘ quotientPoint) x (0,x.2) := by
  have h := congrArg (fderiv ℝ (f ∘ quotientPoint) x) (arc_resolve x)
  simp only [map_sum,map_add,map_smul,smul_eq_mul] at h
  simp only [arc_D_lift hn hf,arcY]
  exact h

end Roots
end MaxwellNetwork
