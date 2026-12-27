import RootTorus
import GraphLimit

/-! Exact mass-conjugation of the finite comparison graph at moving endpoints. -/
noncomputable section
open Filter Real Set MeasureTheory Finset
open scoped Topology ENNReal NNReal
namespace MaxwellNetwork
namespace Roots

variable {n : ℕ}

open BridgeSpectrum

def amp (T : ℝ) (d : Coord n) (i : Fin n) := exp (-d i / (2*T))
def off (T : ℝ) (d : Coord n) (i j : Fin n) := exp (-(d i - d j)^2/(4*T))
def diagTerm (T : ℝ) (d : Coord n) (i j : Fin n) :=
  exp ((d i-d j)/(2*T) - (d i-d j)^2/(4*T))

theorem off_symm (T : ℝ) (d : Coord n) (i j : Fin n) : off T d i j = off T d j i := by
  simp only [off,sub_sq_comm (d i) (d j)]

theorem diag_ratio (T : ℝ) (d : Coord n) (i j : Fin n) :
    diagTerm T d i j = off T d i j * (amp T d j / amp T d i) := by
  rw [diagTerm,off,amp,amp,← exp_sub,← exp_add]
  congr 1
  ring

def saddle (d : Coord n) (i j : Fin n) :=
  (height d i + height d j)/2 + 1/4 + (d i-d j)^2/4

theorem saddle_weight (T : ℝ) (d : Coord n) (hd : ∑ k, d k = 0) (i j : Fin n) :
    exp ((height d i-saddle d i j)/T) = exp (-1/(4*T)) * diagTerm T d i j ∧
    exp (((height d i+height d j)/2-saddle d i j)/T) = exp (-1/(4*T)) * off T d i j := by
  rw [diagTerm,off,← exp_add,← exp_add,saddle,height_eq d hd,height_eq d hd]
  by_cases h : T = 0
  · simp [h]
  constructor <;> congr 1 <;> field_simp <;> ring

def conductance (c T : ℝ) (d : Coord n) (i j : Fin n) :=
  c/2 * off T d i j * amp T d i * amp T d j

def order (n : ℕ) : Fin (n*n) ≃ Fin n × Fin n := finProdFinEquiv.symm

def network {c : ℝ} (hc : 0 < c) (T : ℝ) (d : Coord n) : Graph n (n*n) where
  src e := (order n e).1
  dst e := (order n e).2
  mass i := amp T d i ^ 2
  weight e := conductance c T d (order n e).1 (order n e).2
  mpos _ := by unfold amp; positivity
  wpos _ := by unfold conductance amp off; positivity
  linked i j := Relation.EqvGen.rel _ _ ⟨(order n).symm (i,j),by simp,by simp⟩

variable {c : ℝ} (hc : 0 < c) (T : ℝ) (d : Coord n)

theorem read_network (x : Vertices n) (i : Fin n) :
    (network hc T d).read i x = x i / amp T d i := by
  rw [Graph.read_apply]
  exact congrArg (fun a => x i/a) (Real.sqrt_sq (show 0 ≤ amp T d i from (exp_pos _).le))

theorem network_sum (x : Vertices n) :
    (network hc T d).q x = ∑ i, ∑ j, conductance c T d i j *
      (x j / amp T d j - x i / amp T d i)^2 := by
  rw [Graph.energy_sum,← (order n).symm.sum_comp, Fintype.sum_prod_type]
  simp only [read_network]
  simp only [network,Equiv.apply_symm_apply]
  refine sum_congr rfl (fun i _ => sum_congr rfl fun j _ => ?_)
  rw [Equiv.apply_symm_apply]

def coupling (i j : Fin n) (x : Coord n) :=
  diagTerm T d i j * x i - off T d i j * x j

def splitOp (x : Coord n) : Coord n := fun i => ∑ j, coupling T d i j x

theorem one_edge (i j : Fin n) (x : Coord n) :
    conductance c T d i j * (x j / amp T d j - x i / amp T d i)^2 =
      c/2 * (x i * coupling T d i j x + x j * coupling T d j i x) := by
  have hi : 0 < amp T d i := exp_pos _
  have hj : 0 < amp T d j := exp_pos _
  simp only [conductance,coupling,diag_ratio,off_symm T d j i]
  field_simp
  ring

theorem network_matrix (x : Vertices n) :
    (network hc T d).q x = c * ∑ i, x i * splitOp T d x i := by
  rw [network_sum]
  simp only [one_edge,← mul_sum,sum_add_distrib]
  have he : (∑ i, ∑ j, x j * coupling T d j i x) = ∑ j, ∑ i, x j * coupling T d j i x :=
    sum_comm
  rw [he]
  simp only [splitOp,← mul_sum]
  ring

theorem symmetric_network (x : Vertices n) :
    (network hc T (0 : Coord n)).q x = completeForm n c x := by
  rw [network_sum]
  simp only [conductance,amp,off,Pi.zero_apply,sub_zero,neg_zero,zero_div,exp_zero,
    div_one,mul_one,zero_pow (by decide : 2 ≠ 0),← mul_sum]
  unfold completeForm
  rw [sum_comm]
  ring

theorem matrix_kernel (x : Vertices n) :
    (∑ i, x i * splitOp T d x i) = 0 ↔
      ∀ i j, x i / amp T d i = x j / amp T d j := by
  have h := (network one_pos T d).kernel x
  simpa only [network_matrix,one_mul,read_network] using h

end Roots
end MaxwellNetwork
