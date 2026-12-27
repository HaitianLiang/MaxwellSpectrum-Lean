import ArcBracket

/-! The inverse spatial weight and the transverse coordinate descend to the quotient as smooth multipliers. -/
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

def arcW (z : Full n) := (√(pulseSize z.2))⁻¹
def arcCross (hn : 3 ≤ n) (i : Fin n) (z : Full n) := arcB (liftState hn z) i

theorem arc_cross_lift (hn : 3 ≤ n) (i : Fin n) (x : Cover n) :
    arcCross hn i (quotientPoint x) = arcB x i := by
  obtain ⟨k,hk⟩ := same_lift (liftState_spec hn (quotientPoint x))
  rw [arcCross,hk,arcB,arcB]
  have h : 2*π*(x.1 + shift k) i = 2*π*x.1 i + (k.val i:ℝ)*(2*π) := by
    simp only [Pi.add_apply,shift,embed]
    ring
  simp only [h,cos_add_int_mul_two_pi,sin_add_int_mul_two_pi]

theorem arc_cross_smooth (hn : 3 ≤ n) (i : Fin n) :
    ContDiff ℝ ∞ (arcCross hn i ∘ quotientPoint) := by
  simp only [Function.comp_def,arc_cross_lift,arcB]
  have h : ContDiff ℝ ∞ (fun z : Cover n => 2*π*z.1 i) :=
    contDiff_const.mul ((contDiff_apply ℝ ℝ i).comp contDiff_fst)
  have hi : ContDiff ℝ ∞ (fun z : Cover n => z.2 i) :=
    (contDiff_apply ℝ Point i).comp contDiff_snd
  exact ((contDiff_fst.comp hi).neg.mul h.sin).add ((contDiff_snd.comp hi).mul h.cos)

theorem arc_w_smooth (hn : 3 ≤ n) : ContDiff ℝ ∞ (arcW (n := n) ∘ quotientPoint) := by
  have h (x : Cover n) : 0 < pulseSize x.2 := lt_of_lt_of_le zero_lt_one (pulseSize_ge hn x.2)
  exact (arc_size_cont.sqrt (fun x => (h x).ne')).inv (fun x => (sqrt_pos.mpr (h x)).ne')

def arcF (f : Full n → ℝ) (z : Full n) := arcW z*f z
def arcH (hn : 3 ≤ n) (L : ℝ) (i : Fin n) (u : Dir n) (f : Full n → ℝ) (z : Full n) :=
  L*(arcCross hn i z*(arcW z*arcD hn u f z))

theorem arcF_test (hn : 3 ≤ n) {f : Full n → ℝ} (hf : testClass f) : testClass (arcF f) :=
  arc_times_test hf (arc_w_smooth hn)

theorem arcH_test (hn : 3 ≤ n) {f : Full n → ℝ} (hf : testClass f) (L : ℝ) (i : Fin n) (u : Dir n) :
    testClass (arcH hn L i u f) :=
  arc_const_test _ (arc_times_test (arcF_test hn (arc_D_test hn hf u)) (arc_cross_smooth hn i))

theorem arc_size_move (x : Cover n) (i : Fin n) (s : ℝ) :
    pulseSize (runField x s (.inr i)).2 = pulseSize x.2+(2*s*arcA x i+s^2) := by
  have he (j : Fin n) : pointSq ((runField x s (.inr i)).2 j) =
      pointSq (x.2 j) + if j = i then 2*s*arcA x i+s^2 else 0 := by
    by_cases hj : j = i
    · subst j
      simp [runField,pointSq,field,axis,arcA]
      linear_combination s^2*sin_sq_add_cos_sq (2*π*x.1 i)
    simp [runField,field,axis,hj]
  simp only [pulseSize,spatialSq,he,sum_add_distrib,sum_ite_eq',Finset.mem_univ,if_true,add_assoc]

theorem arc_cross_v (hn : 3 ≤ n) (x : Cover n) (i : Fin n) :
    HasDerivAt (fun s => arcCross hn i (arcFlow hn s (.inl i) (quotientPoint x)))
      (-arcOmega n*arcA x i) 0 := by
  have hd : HasDerivAt (fun s : ℝ => 2*π*(x.1 i+s*ray i i)) (2*π*ray i i) 0 := by
    simpa using ((((hasDerivAt_id' (0:ℝ)).mul_const (ray i i)).const_add (x.1 i)).const_mul (2*π))
  simp only [arc_flow_lift,arc_cross_lift,runField,arcB,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  convert (hd.sin.const_mul (-(x.2 i).1)).add (hd.cos.const_mul (x.2 i).2) using 1
  simp [arcOmega,arcA,ray,axis];ring

theorem arc_cross_x (hn : 3 ≤ n) (x : Cover n) (i : Fin n) :
    HasDerivAt (fun s => arcCross hn i (arcFlow hn s (.inr i) (quotientPoint x))) 0 0 := by
  have he (s : ℝ) : arcCross hn i (arcFlow hn s (.inr i) (quotientPoint x)) = arcB x i := by
    rw [arc_flow_lift,arc_cross_lift]
    simp [runField,arcB,field,axis];ring
  simp only [he]
  exact hasDerivAt_const _ _

end Roots
end MaxwellNetwork
