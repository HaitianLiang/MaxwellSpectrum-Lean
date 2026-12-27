import ArcWeak

/-! Rotating coordinates and resolution of the full spatial dilation vector in horizontal and bracket directions. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open ProbabilityTheory BridgeSpectrum BridgeSpectrum.Vision BridgeSpectrum.Vision.Lift
open BridgeSpectrum.Vision.Lift.Sew WienerTree

open Pair.Rotating Regularity


def arcOmega (n : ℕ) := 2*π*(1-1/(n:ℝ))
theorem arcOmega_ge (hn : 3 ≤ n) : 1 ≤ arcOmega n := by
  unfold arcOmega
  have hh := (reciprocal hn).2
  nlinarith [Real.pi_gt_three]

def arcA (x : Cover n) (i : Fin n) :=
  (x.2 i).1*cos (2*π*x.1 i)+(x.2 i).2*sin (2*π*x.1 i)
def arcB (x : Cover n) (i : Fin n) :=
  -(x.2 i).1*sin (2*π*x.1 i)+(x.2 i).2*cos (2*π*x.1 i)

def arcNormal (x : Cover n) (i : Fin n) : Cover n :=
  (0,fun j => axis i j • normal x.1 j)

theorem arc_size_frame (_hn : 3 ≤ n) (x : Cover n) (i : Fin n) :
    arcA x i ^ 2 ≤ pulseSize x.2 ∧ arcB x i ^ 2 ≤ pulseSize x.2 := by
  have he : arcA x i ^ 2 + arcB x i ^ 2 = pointSq (x.2 i) := by
    unfold arcA arcB pointSq
    linear_combination ((x.2 i).1^2+(x.2 i).2^2)*sin_sq_add_cos_sq (2*π*x.1 i)
  have h : pointSq (x.2 i) ≤ spatialSq x.2 := single_le_sum (f := fun j => pointSq (x.2 j))
    (fun j _ => by unfold pointSq; positivity) (Finset.mem_univ i)
  unfold pulseSize
  constructor <;> linarith [sq_nonneg (arcA x i),sq_nonneg (arcB x i)]

theorem arc_resolve (x : Cover n) :
    (∑ i, (arcA x i • tangent x (.inr i) + arcB x i • arcNormal x i)) = ((0,x.2) : Cover n) := by
  apply Prod.ext
  · simp [Prod.fst_sum,tangent,arcNormal]
  simp only [Prod.snd_sum,Prod.snd_add,Prod.smul_snd,tangent,arcNormal]
  funext j
  rw [Finset.sum_apply,Finset.sum_eq_single j]
  · simp only [Pi.add_apply,Pi.smul_apply,field,normal,axis,if_true,one_smul,one_mul]
    apply Prod.ext <;> simp only [arcA,arcB,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
      Prod.smul_snd,smul_eq_mul]
    · linear_combination (x.2 j).1*sin_sq_add_cos_sq (2*π*x.1 j)
    · linear_combination (x.2 j).2*sin_sq_add_cos_sq (2*π*x.1 j)
  · intro k _ hk
    simp [field,axis,Ne.symm hk]
  simp

theorem arc_deriv_normal (x : Cover n) (i : Fin n) :
    HasDerivAt (fun s => tangent (runField x s (.inl i)) (.inr i))
      (arcOmega n • arcNormal x i) 0 := by
  have hh : HasDerivAt (fun s : ℝ => field (0,axis i) (x.1+s • ray i))
      (arcOmega n • (arcNormal x i).2) 0 := by
    apply hasDerivAt_pi.mpr
    intro j
    have hd : HasDerivAt (fun s : ℝ => 2*π*(x.1 j+s*ray i j)) (2*π*ray i j) 0 := by
      simpa using ((((hasDerivAt_id' (0:ℝ)).mul_const (ray i j)).const_add (x.1 j)).const_mul (2*π))
    have h := (hd.cos.const_mul (axis i j)).prodMk (hd.sin.const_mul (axis i j))
    simp only [field,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    convert h using 1
    by_cases he : j = i
    · subst j;ext <;> simp [arcNormal,normal,axis,arcOmega,ray] <;> ring
    ext <;> simp [arcNormal,normal,axis,he]
  simpa only [arcNormal,Prod.smul_mk,smul_zero] using (hasDerivAt_const (0:ℝ) (0:Coord n)).prodMk hh

end Roots
end MaxwellNetwork
