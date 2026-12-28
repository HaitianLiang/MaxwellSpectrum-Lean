import CoreAverage

/-! Extension of the estimates and reduction at a fixed duration. -/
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

namespace Averaging
open Cover
variable (V : Averaging A L T K)

def loss (n d : ℕ) (ℓ : ℝ) := 4+2*(n:ℝ)+2*factor d ℓ
theorem loss_one : 1 ≤ loss n d ℓ := by
  unfold loss
  linarith [factor0 (d:=d) (ℓ:=ℓ),Nat.cast_nonneg (α:=ℝ) n]

theorem core_fast (ht : 0 < T) (hu : T ≤ 1) (hk : 1 ≤ K) (x : V.core) :
    ‖L x.val‖^2 ≤ loss n d ℓ*K^2*(‖A.means T (V.avg x)‖^2+energy L x.val) := by
  have hp : 0 < K := by linarith
  have h0 := V.pos x.val
  have h1 : 0 ≤ factor d ℓ := factor0
  have hd := V.controls x
  have hm := (V.upper _).trans (mul_le_mul_of_nonneg_left
    ((A.mass_le ht hu _).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hd.2 h1))) hp.le)
  apply (split_norm (L x.val) (L (V.lift (V.avg x)))).trans
  have hk2 : K ≤ K^2 := by nlinarith
  have hb : 2*K+2*factor d ℓ*K^2 ≤ loss n d ℓ*K^2 := by
    unfold loss; nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sq_nonneg K)]
  have ha : 2*K*n ≤ loss n d ℓ*K^2 := by
    unfold loss
    nlinarith [mul_le_mul_of_nonneg_right hk2 (Nat.cast_nonneg (α:=ℝ) n),mul_nonneg h1 (sq_nonneg K)]
  linarith only [hd.1,hm,mul_le_mul_of_nonneg_right hb h0,
    mul_le_mul_of_nonneg_right ha (sq_nonneg ‖A.means T (V.avg x)‖)]

include V in
theorem observe (ht : 0 < T) (hu : T ≤ 1) (hk : 1 ≤ K) :
    ∃ C : Observation L (Coeff n) (loss n d ℓ*K^2), DoubleAction L C.P ∧
      ∀ x i j, (C.P x i-C.P x j)^2 ≤
        (2*factor d ℓ*K*exp ((ℓ^2/2)/T))*energy L x := by
  obtain ⟨P,hP⟩ := V.extend hk
  have hp : 0 < K := by linarith
  have hc : 0 < loss n d ℓ := lt_of_lt_of_le one_pos loss_one
  have hf (x : D) : ‖L x‖^2 ≤ loss n d ℓ*K^2*(‖P x‖^2+energy L x) := by
    refine V.dense.induction_on x (p:=fun x => ‖L x‖^2 ≤ loss n d ℓ*K^2*(‖P x‖^2+energy L x))
      (isClosed_le (by fun_prop) (by unfold energy; fun_prop)) ?_
    intro z
    change ‖L z.val‖^2 ≤ loss n d ℓ*K^2*(‖P z.val‖^2+energy L z.val)
    rw [hP]
    exact V.core_fast ht hu hk z
  refine ⟨⟨P,V.incl,by positivity,hf⟩,V.equivariant P hP,?_⟩
  intro x i j
  let c := 2*factor d ℓ*K*exp ((ℓ^2/2)/T)
  refine V.dense.induction_on x (p:=fun x => (P x i-P x j)^2 ≤ c * energy L x)
    (isClosed_le (by fun_prop) (by unfold energy; fun_prop)) ?_
  intro z
  change (P z.val i-P z.val j)^2 ≤ c * energy L z.val
  rw [hP]
  have h0 := factor0 (ℓ:=ℓ) (d:=d)
  exact (A.difference ht hu _ i j).trans
    ((mul_le_mul_of_nonneg_left (V.controls z).2 (by positivity :
      0 ≤ 2*factor d ℓ*exp ((ℓ^2/2)/T))).trans (by unfold c; exact le_of_eq (by ring)))

include V in
theorem recover_trial {u B : ℝ} (hb : 0 < B) (hk : 1 ≤ K)
    (U : Coeff n →ₗ[ℝ] A.tests) (hU : ∀ a, lengthSq a ≤ 2*A.mass T (U a) ∧
      A.cost T (U a) ≤ B*exp (-u/T)*lengthSq a) :
    2*B*K^2*exp (-u/T) ∈ bounds L.toLinearMap (energy L) n := by
  have hp : 0 < K := by linarith
  have hh (a) : lengthSq a ≤ 2*K*‖L (V.lift (U a))‖^2 :=
    (hU a).1.trans (by linarith only [V.lower (U a)])
  refine ⟨by positivity,V.lift.comp U,?_,?_⟩
  · apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    change V.lift (U a) = 0 at ha
    have h := hh a
    rw [ha,map_zero,norm_zero] at h
    funext i
    have hx : (a i)^2 ≤ lengthSq a :=
      single_le_sum (f:=fun j => (a j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)
    change a i = 0
    nlinarith [sq_nonneg (a i)]
  intro a
  have h := (hU a).2.trans (mul_le_mul_of_nonneg_left (hh a) (by positivity))
  apply (V.recover _).trans
  apply (mul_le_mul_of_nonneg_left h hp.le).trans
  simp only [LinearMap.comp_apply,ContinuousLinearMap.coe_coe]
  exact le_of_eq (by ring)

include V in
theorem fixed [CompleteSpace D] (hn : 2 ≤ n) (ht : 0 < T) (hu : T ≤ 1) (hk : 1 ≤ K)
    {s : ℝ} (hs : s ∈ bounds L.toLinearMap (energy L) n) (h : s < 1/(4*(loss n d ℓ*K^2))) :
    IsolatedCluster L n (1/(4*(loss n d ℓ*K^2))) ∧
      1 ≤ loss n d ℓ ^ 2*K^3*exp ((ℓ^2/2)/T)*lowValue L 1 ∧ lowValue L 1 ≤ s := by
  obtain ⟨C,ha,hd⟩ := V.observe ht hu hk
  obtain ⟨he,hlo,hhi⟩ := C.reduction hn V.pos V.one V.unit V.ground ha hd hs h
  refine ⟨he,hlo.trans (mul_le_mul_of_nonneg_right ?_ he.2.1.le),hhi⟩
  have h0 : 0 < loss n d ℓ := lt_of_lt_of_le one_pos loss_one
  have hp : 0 < K := by linarith
  have hv : 1 ≤ exp ((ℓ^2/2)/T) := Real.one_le_exp_iff.mpr (by positivity)
  have hh : 1 ≤ K*exp ((ℓ^2/2)/T) := one_le_mul_of_one_le_of_one_le hk hv
  rw [show loss n d ℓ ^ 2*K^3*exp ((ℓ^2/2)/T) =
    loss n d ℓ*K^2*(loss n d ℓ*K*exp ((ℓ^2/2)/T)) by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold loss
  linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (by positivity : 0 ≤ K*exp ((ℓ^2/2)/T))]

end Averaging
end Angular
end MaxwellNetwork.Roots
