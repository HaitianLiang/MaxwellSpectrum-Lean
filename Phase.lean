import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Geometric height calculations and optimization of the scaled profile. -/
open Real
noncomputable section
namespace SharpPhase

def depth (P r d : ℝ) : ℝ :=
  (max (P/2 - max r (1-r) * max d (P-d)) 0)^2 / (2*r*(1-r))

def height (P r d : ℝ) : ℝ :=
  P^2 / (8*r) + (P/2-d)^2 / (2*(1-r))

theorem cost_differences (P r d : ℝ) (hr : 0 < r) (hr' : r < 1) :
    height P r d - d^2/2 = (P/2-r*d)^2 / (2*r*(1-r)) ∧
    height P r d - (P-d)^2/2 = (P/2-r*(P-d))^2 / (2*r*(1-r)) := by
  have hh := sub_pos.mpr hr'
  unfold height
  constructor
  · field_simp
    ring
  · field_simp
    ring

theorem positive_region (P r d : ℝ) (hr : 0 < r) (hr' : r < 1) :
    0 < depth P r d ↔ max r (1-r) * max d (P-d) < P/2 := by
  unfold depth
  have hu : 0 < 2*r*(1-r) := by have h := sub_pos.mpr hr'; positivity
  by_cases h : max r (1-r) * max d (P-d) < P/2
  · rw [max_eq_left (sub_pos.mpr h).le]
    exact iff_of_true (div_pos (sq_pos_of_pos (sub_pos.mpr h)) hu) h
  · rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]
    simp [h]

private theorem upper {P R L : ℝ} (hp : 0 < P) (hr : 1/2 ≤ R) (hr' : R < 1)
    (hl : P/2 ≤ L) :
    let v := (max (P/2-R*L) 0)^2 / (2*R*(1-R))
    v ≤ P^2/8 ∧ (v = P^2/8 → R = 1/2 ∧ L = P/2) := by
  have hr0 : 0 < R := by linarith
  have h₁ := sub_pos.mpr hr'
  have hu : 0 < 2*R*(1-R) := by positivity
  let y := P/2*(1-R)
  have hy : 0 < y := by unfold y; positivity
  let x := max (P/2-R*L) 0
  have hx : 0 ≤ x := le_max_right _ _
  have hxy : x ≤ y := by
    apply max_le _ hy.le
    unfold y
    nlinarith only [mul_le_mul_of_nonneg_left hl hr0.le]
  have hstep : x^2 / (2*R*(1-R)) ≤ y^2 / (2*R*(1-R)) :=
    div_le_div_of_nonneg_right ((sq_le_sq₀ hx hy.le).mpr hxy) hu.le
  have hid : y^2 / (2*R*(1-R)) = (P^2/8) * ((1-R)/R) := by
    unfold y
    field_simp
    ring
  have hm := (div_le_one hr0).mpr (show 1-R ≤ R by linarith)
  have hfin : y^2 / (2*R*(1-R)) ≤ P^2/8 := by
    rw [hid]
    exact mul_le_of_le_one_right (by positivity) hm
  refine ⟨hstep.trans hfin, ?_⟩
  intro eq
  change x^2 / (2*R*(1-R)) = P^2/8 at eq
  have ey := le_antisymm hfin (eq ▸ hstep : P^2/8 ≤ y^2 / (2*R*(1-R)))
  have eR : R = 1/2 := by
    by_contra h
    have hstrict : (1-R)/R < 1 := (div_lt_one hr0).mpr (by have hh := lt_of_le_of_ne hr (Ne.symm h); linarith)
    have hpos : 0 < P^2/8 := by positivity
    have := mul_lt_mul_of_pos_left hstrict hpos
    linarith only [hid,ey,this]
  have exy : x = y := by
    apply le_antisymm hxy
    by_contra hneg
    have h := lt_of_not_ge hneg
    have ht := div_lt_div_of_pos_right ((sq_lt_sq₀ hx hy.le).mpr h) hu
    linarith only [eq,ey,ht]
  refine ⟨eR,?_⟩
  unfold x at exy
  rcases max_choice (P/2-R*L) 0 with he|he
  · rw [he,eR] at exy
    unfold y at exy
    rw [eR] at exy
    linarith
  · linarith only [he,exy,hy]

theorem unique_maximum {P r d : ℝ} (hp : 0 < P) (hr : 0 < r) (hr' : r < 1) :
    depth P r d ≤ P^2/8 ∧ (depth P r d = P^2/8 ↔ r = 1/2 ∧ d = P/2) := by
  let R := max r (1-r)
  let L := max d (P-d)
  have hR : 1/2 ≤ R := by
    unfold R
    linarith [le_max_left r (1-r),le_max_right r (1-r)]
  have hR' : R < 1 := max_lt hr' (by linarith)
  have hL : P/2 ≤ L := by
    unfold L
    linarith [le_max_left d (P-d),le_max_right d (P-d)]
  have h := upper hp hR hR' hL
  have hu : 2*r*(1-r) = 2*R*(1-R) := by
    unfold R
    rcases max_choice r (1-r) with h|h
    · rw [h]
    · rw [h]
      ring
  have eq : depth P r d = (max (P/2-R*L) 0)^2 / (2*R*(1-R)) := by
    unfold depth
    rw [hu]
  refine ⟨eq.le.trans h.1, ?_, ?_⟩
  · intro hh
    obtain ⟨er,el⟩ := h.2 (eq.symm.trans hh)
    unfold R at er
    unfold L at el
    constructor
    · linarith [le_max_left r (1-r),le_max_right r (1-r)]
    · linarith [le_max_left d (P-d),le_max_right d (P-d)]
  · rintro ⟨rfl,rfl⟩
    unfold depth
    rw [show (1:ℝ)-1/2 = 1/2 by norm_num, show P-P/2 = P/2 by ring,
        max_self, max_self, max_eq_left (by linarith)]
    ring

def factor (A B t : ℝ) := A*exp t + B*exp (-t)

theorem factor_minimum {A B : ℝ} (ha : 0 < A) (hb : 0 < B) (t : ℝ) :
    2 * √(A*B) ≤ factor A B t ∧
    (factor A B t = 2 * √(A*B) ↔ t = log (B/A)/2) := by
  have hp : 0 < factor A B t := by unfold factor; positivity
  have hl : 0 < 2 * √(A*B) := by positivity
  have hprod : exp t * exp (-t) = 1 := by rw [← exp_add]; simp
  have he : (factor A B t)^2 - (2*√(A*B))^2 = (A*exp t-B*exp (-t))^2 := by
    rw [mul_pow,Real.sq_sqrt (mul_pos ha hb).le]
    unfold factor
    linear_combination 4*A*B*hprod
  have hmin := (sq_le_sq₀ hl.le hp.le).mp (by linarith only [he, sq_nonneg (A*exp t-B*exp (-t))])
  refine ⟨hmin, ?_, ?_⟩
  · intro h
    have hh : (A*exp t-B*exp (-t))^2 = 0 := by rw [← he,h,sub_self]
    have hsub := sub_eq_zero.mp (sq_eq_zero_iff.mp hh)
    have heq : exp (t+t) = B/A := by
      rw [exp_add]
      apply (eq_div_iff ha.ne').mpr
      calc
        _ = (A*exp t)*exp t := by ring
        _ = B := by rw [hsub]; linear_combination B*hprod
    have hlog := congrArg log heq
    rw [log_exp] at hlog
    linarith
  · intro h
    have ht : exp t * exp t = B/A := by
      rw [← exp_add, show t+t = log (B/A) by linarith,exp_log (div_pos hb ha)]
    have ht' := (eq_div_iff ha.ne').mp ht
    have hs : A*exp t-B*exp (-t) = 0 := by
      apply (mul_eq_zero.mp (show (A*exp t-B*exp (-t))*exp t = 0 by
        linear_combination ht' - B*hprod)).resolve_right (exp_pos _).ne'
    rw [hs] at he
    exact le_antisymm ((sq_le_sq₀ hp.le hl.le).mp (by linarith)) hmin

theorem det_asymmetry (x : ℝ) :
    ((1/2+x/π)^2 - (1/π+x/4)^2) - ((1/2-x/π)^2 - (-1/π+x/4)^2) = x/π := by
  ring



/-- Optimization of the product in (11.7), in variables rescaled by the respective half-slopes. -/
theorem joint_optimal {A B C D : ℝ}
    (ha : 0 < A) (hb : 0 < B) (hc : 0 < C) (hd : 0 < D) (x y : ℝ) :
    let m := (2*√(A*B))*(2*√(C*D))
    m ≤ factor A B x * factor C D y ∧
    (factor A B x * factor C D y = m ↔ x = log (B/A)/2 ∧ y = log (D/C)/2) := by
  obtain ⟨h₁,e₁⟩ := factor_minimum ha hb x
  obtain ⟨h₂,e₂⟩ := factor_minimum hc hd y
  have hx : 0 < 2*√(A*B) := by positivity
  have hy : 0 < 2*√(C*D) := by positivity
  have hu := hx.trans_le h₁
  have hv := hy.trans_le h₂
  refine ⟨mul_le_mul h₁ h₂ hy.le hu.le, ?_, ?_⟩
  · intro h
    constructor
    · apply e₁.mp
      apply le_antisymm _ h₁
      by_contra! hs
      exact (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hs h₂ hx.le hv).ne h.symm
    · apply e₂.mp
      apply le_antisymm _ h₂
      by_contra! hs
      have ht := mul_lt_mul_of_pos_left hs hx
      have ht' := mul_le_mul_of_nonneg_right h₁ hv.le
      exact (ht.trans_le ht').ne h.symm
  · rintro ⟨ex,ey⟩
    rw [e₁.mpr ex,e₂.mpr ey]

/-- Evaluation of (7.1) at the projective constants at zero displacement and zero tilt. -/
theorem projective_constant :
    let D := (1:ℝ)/4 - 1/π^2
    let K := 2 / (π*√D) / √(1+1/(2*D))
    let W := 1 / (2*π*√D)
    √(2/π) * (K+K) * (1/W+1/W) =
      16*√(2*(π^2-4)/(π*(3*π^2-4))) := by
  let D := (1:ℝ)/4 - 1/π^2
  have hpi : 4 < π^2 := by nlinarith [Real.pi_gt_three]
  have hD : 0 < D := by
    unfold D
    exact sub_pos.mpr ((div_lt_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith))
  have hh : 0 < 1+1/(2*D) := by positivity
  have hid : 2*(π^2-4)/(π*(3*π^2-4)) = (2/π)/(1+1/(2*D)) := by
    unfold D
    have h₁ : 0 < 3*π^2-4 := by linarith
    have h₂ : 0 < π^2-4 := by linarith
    field_simp
    ring
  dsimp only
  rw [hid, Real.sqrt_div (by positivity : 0 ≤ (2:ℝ)/π)]
  change √(2/π) * (2/(π*√D)/√(1+1/(2*D))+2/(π*√D)/√(1+1/(2*D))) *
    (1/(1/(2*π*√D))+1/(1/(2*π*√D))) =
    16*(√(2/π)/√(1+1/(2*D)))
  field_simp
  ring

end SharpPhase

