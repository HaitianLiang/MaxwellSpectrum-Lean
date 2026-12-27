import CompleteGraph
import Conclusion
/-! A finite connected multigraph, allowing loops and parallel contacts.
Vertex coordinates are multiplied by the square root of the sector mass. -/
noncomputable section
open Filter
open scoped Topology RealInnerProductSpace
namespace BridgeSpectrum

structure Graph (n m : ℕ) where
  src : Fin m → Fin n
  dst : Fin m → Fin n
  mass : Fin n → ℝ
  weight : Fin m → ℝ
  mpos : ∀ i, 0 < mass i
  wpos : ∀ e, 0 < weight e
  linked : ∀ i j, Relation.EqvGen (fun x y => ∃ e, src e = x ∧ dst e = y) i j

namespace Graph
variable {n m k : ℕ} (G : Graph n m)

def read (i : Fin n) : Vertices n →L[ℝ] ℝ :=
  (Real.sqrt (G.mass i))⁻¹ • EuclideanSpace.proj i

theorem read_apply (i : Fin n) (x : Vertices n) :
    G.read i x = x i / Real.sqrt (G.mass i) := by
  change (Real.sqrt (G.mass i))⁻¹ * x i = _
  rw [div_eq_inv_mul]

def jump (e : Fin m) := G.read (G.dst e) - G.read (G.src e)
def bilinear : Vertices n →L[ℝ] Vertices n →L[ℝ] ℝ :=
  ∑ e, G.weight e • (G.jump e).smulRight (G.jump e)

def q (x : Vertices n) := G.bilinear x x

theorem bilinear_sum (x y : Vertices n) :
    G.bilinear x y = ∑ e, G.weight e*(G.jump e x * G.jump e y) := by
  simp only [bilinear,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply,smul_eq_mul]

theorem energy_sum (x : Vertices n) :
    G.q x = ∑ e, G.weight e * (G.read (G.dst e) x - G.read (G.src e) x)^2 := by
  simp only [q,bilinear_sum,jump,ContinuousLinearMap.sub_apply,sq]

theorem pos (x : Vertices n) : 0 ≤ G.q x := by
  rw [energy_sum]
  exact Finset.sum_nonneg fun e _ => mul_nonneg (G.wpos e).le (sq_nonneg _)

theorem symm (x y : Vertices n) : G.bilinear x y = G.bilinear y x := by
  rw [bilinear_sum,bilinear_sum]
  exact Finset.sum_congr rfl fun e _ => by rw [mul_comm (G.jump e x)]

def lift {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (J : Vertices n →ₗᵢ[ℝ] H) : Form (Vertices n) H :=
  Form.lift J G.bilinear G.symm G.pos

theorem kernel (x : Vertices n) : G.q x = 0 ↔ ∀ i j, G.read i x = G.read j x := by
  rw [energy_sum,Finset.sum_eq_zero_iff_of_nonneg
    (fun e _ => mul_nonneg (G.wpos e).le (sq_nonneg _))]
  constructor
  · intro h i j
    have path := G.linked i j
    induction path with
    | rel a b he =>
      obtain ⟨e,rfl,rfl⟩ := he
      have hu := (mul_eq_zero.mp (h e (Finset.mem_univ _))).resolve_left (G.wpos e).ne'
      exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hu)).symm
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih hj => exact ih.trans hj
  · intro h e _
    rw [h (G.dst e) (G.src e),sub_self]
    simp

def constant : Vertices n :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm (fun i => Real.sqrt (G.mass i))

theorem read_constant (i : Fin n) : G.read i G.constant = 1 := by
  rw [read_apply]
  exact div_self (Real.sqrt_pos.mpr (G.mpos i)).ne'

theorem zero_trial (hn : 0 < n) : 0 ∈ bounds LinearMap.id G.q 1 := by
  let U : Coeff 1 →ₗ[ℝ] Vertices n :=
    { toFun := fun a => a 0 • G.constant
      map_add' := fun _ _ => add_smul _ _ _
      map_smul' := fun _ _ => mul_smul _ _ _ }
  refine ⟨le_rfl,U,?_,?_⟩
  · intro x y he
    have h := congrArg (G.read ⟨0,hn⟩) he
    change G.read _ (x 0 • G.constant) = G.read _ (y 0 • G.constant) at h
    simp only [map_smul,read_constant,smul_eq_mul,mul_one] at h
    funext i
    rw [Subsingleton.elim i 0,h]
  · intro x
    rw [zero_mul]
    apply le_of_eq
    rw [kernel]
    intro i j
    change G.read i (x 0 • G.constant) = G.read j (x 0 • G.constant)
    rw [map_smul,map_smul,read_constant,read_constant]

theorem trial (hk : k ≤ n) : ‖G.bilinear‖ ∈ bounds LinearMap.id G.q k := by
  refine ⟨norm_nonneg G.bilinear,pad n k,pad_injective hk,?_⟩
  intro a
  let x := pad n k a
  change G.bilinear x x ≤ ‖G.bilinear‖ * ‖x‖^2
  calc
    _ ≤ ‖G.bilinear x x‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
    _ ≤ ‖G.bilinear x‖*‖x‖ := (G.bilinear x).le_opNorm x
    _ ≤ ‖G.bilinear‖*‖x‖*‖x‖ :=
        mul_le_mul_of_nonneg_right (G.bilinear.le_opNorm _) (norm_nonneg _)
    _ = _ := by ring

def gamma (k : ℕ) := level LinearMap.id G.q k

theorem full (x : Vertices n) : G.q x ≤ G.gamma n * ‖x‖^2 := by
  by_cases h : x = 0
  · simp [h,q]
  have hp := norm_pos_iff.mpr h
  apply (div_le_iff₀ (pow_pos hp 2)).mp
  refine le_csInf ⟨_,G.trial le_rfl⟩ ?_
  rintro r ⟨_,U,hu,hU⟩
  have hs : Function.Surjective U :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [Coeff,Vertices])).mp hu
  obtain ⟨y,hy⟩ := hs x
  apply (div_le_iff₀ (pow_pos hp 2)).mpr
  rw [← hy]
  exact hU y

theorem top_trial (hk : k ≤ n) : G.gamma n ∈ bounds LinearMap.id G.q k :=
  ⟨level_nonneg ⟨_,G.trial le_rfl⟩,pad n k,pad_injective hk,fun _ => G.full _⟩


theorem pinned_lower (i : Fin n) :
    ∃ a > (0:ℝ), ∀ x, G.read i x = 0 → ‖x‖ = 1 → a ≤ G.q x := by
  let S := Metric.sphere (0 : Vertices n) 1 ∩ {x | G.read i x = 0}
  have hS : IsCompact S := (isCompact_sphere _ _).inter_right
    (isClosed_eq (G.read i).continuous continuous_const)
  have hmem (x : Vertices n) (hx : G.read i x = 0) (hn : ‖x‖ = 1) :
      x ∈ S := ⟨by simpa [Metric.mem_sphere] using hn,hx⟩
  by_cases hs : S.Nonempty
  · have hq : Continuous G.q := by unfold q; fun_prop
    obtain ⟨x,hx,hmin⟩ := hS.exists_isMinOn hs hq.continuousOn
    refine ⟨G.q x,?_,fun y hy hn => hmin (hmem y hy hn)⟩
    apply (G.pos x).lt_of_ne
    intro h
    have hx0 : x = 0 := by
      apply PiLp.ext
      intro j
      have h0 : G.read j x = 0 := ((G.kernel x).mp h.symm j i).trans hx.2
      rw [read_apply] at h0
      exact (div_eq_zero_iff.mp h0).resolve_right (Real.sqrt_pos.mpr (G.mpos j)).ne'
    have h1 : ‖x‖ = 1 := by simpa [Metric.mem_sphere] using hx.1
    simp [hx0] at h1
  · exact ⟨1,one_pos,fun x hx hn => (hs ⟨_,hmem x hx hn⟩).elim⟩

theorem gamma_pos (hk : 2 ≤ k) (hkn : k ≤ n) : 0 < G.gamma k := by
  let i : Fin n := ⟨0,by omega⟩
  obtain ⟨a,ha,hpin⟩ := G.pinned_lower i
  apply lt_of_lt_of_le ha
  refine le_csInf ⟨_,G.trial hkn⟩ ?_
  rintro r ⟨_,U,hU,hu⟩
  have hker : ¬ Function.Injective ((G.read i).toLinearMap.comp U) := by
    intro h
    have hf := LinearMap.finrank_le_finrank_of_injective h
    simp [Coeff] at hf
    omega
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot'] at hker
  push_neg at hker
  obtain ⟨x,hx,hx0⟩ := hker
  change G.read i (U x) = 0 at hx
  have hp := norm_pos_iff.mpr ((map_ne_zero_iff U hU).mpr hx0)
  let y := ‖U x‖⁻¹ • x
  have hy : G.read i (U y) = 0 := by unfold y; rw [map_smul,map_smul,hx,smul_zero]
  have hy1 : ‖U y‖ = 1 := by
    unfold y
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
  apply (hpin _ hy hy1).trans
  simpa only [LinearMap.id_apply,hy1,one_pow,mul_one] using hu y

theorem gamma_le (hk : k ≤ n) : G.gamma k ≤ G.gamma n := level_le (G.top_trial hk)

theorem gamma_zero (hn : 0 < n) : G.gamma 1 = 0 :=
  le_antisymm (level_le (G.zero_trial hn)) (level_nonneg ⟨_,G.zero_trial hn⟩)

end Graph
end BridgeSpectrum
