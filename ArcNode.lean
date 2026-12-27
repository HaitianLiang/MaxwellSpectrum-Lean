import ArcMove

/-! Exact likelihood of a dyadic bridge shift. The linear terms in the two likelihoods cancel. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


theorem arc_mid_ratio (s x : ℝ) :
    gaussianPDF 0 (1/4) x * arcExp (2*s*x - s^2/2) = gaussianPDF 0 (1/4) (x-s/2) := by
  unfold gaussianPDF gaussianPDFReal arcExp
  rw [← ENNReal.ofReal_mul (by positivity),mul_assoc,← exp_add]
  congr 3
  push_cast
  ring

def arcMid : ArcMove midLaw where
  step s x := x-s/2
  bias s x := 2*s*x - s^2/2
  fee := 1
  step_meas _ := by fun_prop
  bias_meas _ := by fun_prop
  pair _ _ := by ring
  change s G hG := by
    have hm : Measurable (fun x => arcExp (2*s*x-s^2/2)* G (x-s/2)) := by
      unfold arcExp; fun_prop
    rw [midLaw,gaussianReal_of_var_ne_zero _ (by norm_num : (1/4:ℝ≥0) ≠ 0),
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hm,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hG]
    have reassociate (a b c : ℝ≥0∞) : a*(b*c) = a*b*c := (mul_assoc a b c).symm
    simp only [Pi.mul_apply,reassociate,arc_mid_ratio]
    simpa only [sub_eq_add_neg] using lintegral_add_right_eq_self (μ := (volume : Measure ℝ))
      (fun x => gaussianPDF 0 (1/4) x * G x) (-(s/2))

def ArcMove.scale {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (A : ArcMove μ) (r : ℝ) :
    ArcMove μ where
  step s := A.step (r*s)
  bias s := A.bias (r*s)
  fee := A.fee*r^2
  step_meas s := A.step_meas _
  bias_meas s := A.bias_meas _
  pair s x := by rw [mul_neg,A.pair]; ring
  change s := A.change _

def arcSplit (w : Tree) := (w [],child false w,child true w)

theorem arcSplit_meas : Measurable arcSplit :=
  (measurable_pi_apply _).prodMk ((child_meas _).prodMk (child_meas _))

def arcBranch (b : Bool) (A : ArcMove source) : ArcMove source :=
  (arcMid.prod (if b then (arcStatic source).prod (A.scale (√2))
      else (A.scale (√2)).prod (arcStatic source))).push joinTree arcSplit
    ⟨join_meas,join_law⟩ arcSplit_meas (fun _ => rfl)

def arcTree : ℕ → Bool → ArcMove source
  | 0,_ => arcStatic source
  | m+1,b => arcBranch b (arcTree m false)

theorem arcTree_fee (m : ℕ) (b : Bool) : (arcTree m b).fee = 2^m-1 := by
  induction m generalizing b with
  | zero => simp [arcTree,arcStatic]
  | succ m ih =>
    cases b
    · change 1+((arcTree m false).fee*(√2)^2+0) = _
      rw [sq_sqrt (by norm_num),ih,pow_succ]
      ring
    · change 1+(0+(arcTree m false).fee*(√2)^2) = _
      rw [sq_sqrt (by norm_num),ih,pow_succ]
      ring

end Roots
end MaxwellNetwork
