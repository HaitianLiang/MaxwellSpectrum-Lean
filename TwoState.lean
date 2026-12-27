import CompleteGraph
import Conclusion

/-! Weighted two-state problem in mass-normalised coordinates.
The vertex values u and v become (√m u, √n v). No diffusion input. -/
noncomputable section
open Filter
open scoped Topology RealInnerProductSpace
namespace BridgeSpectrum
namespace Pair

variable {m n c : ℝ}

def contrast (m n : ℝ) : Vertices 2 := !₂[(Real.sqrt m)⁻¹,-(Real.sqrt n)⁻¹]
def rate (m n c : ℝ) := c*(1/m+1/n)
def edge (m n c : ℝ) (x : Vertices 2) := c * ⟪contrast m n,x⟫^2

theorem pair_inner (x y : Vertices 2) : ⟪x,y⟫ = x 0*y 0 + x 1*y 1 := by
  rw [PiLp.inner_apply,Fin.sum_univ_two]
  simp [mul_comm]

theorem contrast_inner (x : Vertices 2) :
    ⟪contrast m n,x⟫ = x 0 / Real.sqrt m - x 1 / Real.sqrt n := by
  rw [pair_inner]
  change (Real.sqrt m)⁻¹ * x 0 + (-(Real.sqrt n)⁻¹) * x 1 = _
  simp only [div_eq_mul_inv]
  ring

theorem edge_values (hm : 0 < m) (hn : 0 < n) (c u v : ℝ) :
    edge m n c !₂[Real.sqrt m*u,Real.sqrt n*v] = c*(u-v)^2 := by
  rw [edge,contrast_inner]
  change c*(Real.sqrt m*u/Real.sqrt m - Real.sqrt n*v/Real.sqrt n)^2 = _
  field_simp

theorem contrast_norm (hm : 0 < m) (hn : 0 < n) :
    ‖contrast m n‖^2 = 1/m+1/n := by
  rw [← real_inner_self_eq_norm_sq,pair_inner]
  change (Real.sqrt m)⁻¹ * (Real.sqrt m)⁻¹ + (-(Real.sqrt n)⁻¹) * (-(Real.sqrt n)⁻¹) = _
  rw [neg_mul_neg, ← sq, ← sq,inv_pow,inv_pow,Real.sq_sqrt hm.le, Real.sq_sqrt hn.le]
  simp

theorem contrast_pos (hm : 0 < m) (hn : 0 < n) : 0 < ‖contrast m n‖^2 := by
  rw [contrast_norm hm hn]; positivity

theorem rate_pos (hm : 0 < m) (hn : 0 < n) (hc : 0 < c) : 0 < rate m n c := by
  unfold rate; positivity

theorem edge_bound (hm : 0 < m) (hn : 0 < n) (hc : 0 ≤ c) (x : Vertices 2) :
    edge m n c x ≤ rate m n c * ‖x‖^2 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (contrast m n) x) 2
  rw [sq_abs,mul_pow,contrast_norm hm hn] at h
  rw [edge,rate,mul_assoc]
  exact mul_le_mul_of_nonneg_left h hc

theorem rate_trial (hm : 0 < m) (hn : 0 < n) (hc : 0 < c) :
    rate m n c ∈ bounds LinearMap.id (edge m n c) 2 :=
  ⟨(rate_pos hm hn hc).le,pad 2 2,pad_injective le_rfl,fun _ => edge_bound hm hn hc.le _⟩

theorem rate_level (hm : 0 < m) (hn : 0 < n) (hc : 0 < c) :
    level LinearMap.id (edge m n c) 2 = rate m n c := by
  have ht := rate_trial hm hn hc
  refine le_antisymm (level_le ht) (le_csInf ⟨_,ht⟩ ?_)
  rintro r ⟨_,U,hu,hU⟩
  have hs : Function.Surjective U :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [Coeff,Vertices])).mp hu
  obtain ⟨x,hx⟩ := hs (contrast m n)
  have hh := hU x
  rw [LinearMap.id_apply,hx,edge,real_inner_self_eq_norm_sq] at hh
  apply le_of_mul_le_mul_right _ (contrast_pos hm hn)
  rw [rate,← contrast_norm hm hn]
  linarith


def constants (m n : ℝ) : Coeff 1 →ₗ[ℝ] Vertices 2 where
  toFun x := x 0 • !₂[Real.sqrt m,Real.sqrt n]
  map_add' := by intro x y; exact add_smul _ _ _
  map_smul' := by intro a x; exact mul_smul _ _ _

theorem zero_trial (hm : 0 < m) (hn : 0 < n) (c : ℝ) :
    (0:ℝ) ∈ bounds LinearMap.id (edge m n c) 1 := by
  refine ⟨le_rfl,constants m n,?_,?_⟩
  · intro x y he
    have h : x 0 * Real.sqrt m = y 0 * Real.sqrt m :=
      congrArg (fun z : Vertices 2 => z 0) he
    funext i
    rw [Subsingleton.elim i (0 : Fin 1)]
    exact mul_right_cancel₀ (Real.sqrt_pos.mpr hm).ne' h
  · intro x
    rw [edge,contrast_inner,zero_mul]
    change c*(x 0*Real.sqrt m/Real.sqrt m - x 0*Real.sqrt n/Real.sqrt n)^2 ≤ 0
    field_simp

variable {D H : Type*} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {L : D →L[ℝ] H} {δ b : ℝ}

theorem pair_band [CompleteSpace D] [CompleteSpace H]
    (C : Comparison L.toLinearMap (energy L) (edge m n c) δ b)
    (hL : ∀ x, 0 ≤ energy L x) (hm : 0 < m) (hn : 0 < n) (hc : 0 < c)
    (hd : δ ≤ 1/8) (hb : b*rate m n c ≤ 1/64) :
    Nonempty (Band L C.J 2 δ b (rate m n c)) ∧
    lowValue L 0 = 0 ∧ 0 < lowValue L 1 := by
  have ht := rate_trial hm hn hc
  refine ⟨low_band C hL hd (by simp [Vertices]) ht hb,?_,?_⟩
  · have h := C.trial_up (by linarith) (zero_trial hm hn c)
    rw [mul_zero] at h
    exact le_antisymm (level_le h) (level_nonneg ⟨_,h⟩)
  · have hv := rate_level hm hn hc
    have hl := C.comparison hd le_rfl ⟨_,ht⟩ (by rw [hv]; linarith)
    have hle := hl.2.1
    rw [hv] at hle
    exact lt_of_lt_of_le (mul_pos (retain_pos (by norm_num) le_rfl) (rate_pos hm hn hc)) hle

theorem pair_limit {ι : Type*} {l : Filter ι} {A : ι → D →L[ℝ] H}
    {m n c d b : ι → ℝ}
    (hpos : ∀ᶠ z in l, 0 < m z ∧ 0 < n z ∧ 0 < c z)
    (C : ∀ᶠ z in l, Nonempty (Comparison (A z).toLinearMap (energy (A z))
      (edge (m z) (n z) (c z)) (d z) (b z)))
    (hd : Tendsto d l (𝓝 0))
    (hb : Tendsto (fun z => b z * rate (m z) (n z) (c z)) l (𝓝 0)) :
    Tendsto (fun z => lowValue (A z) 1 / rate (m z) (n z) (c z)) l (𝓝 1) := by
  let u := fun z => level LinearMap.id (edge (m z) (n z) (c z)) 2
  have he : ∀ᶠ z in l, u z = rate (m z) (n z) (c z) :=
    hpos.mono fun _ h => rate_level h.1 h.2.1 h.2.2
  have hk : ∀ᶠ z in l, (bounds LinearMap.id (edge (m z) (n z) (c z)) 2).Nonempty :=
    hpos.mono fun _ h => ⟨_,rate_trial h.1 h.2.1 h.2.2⟩
  have hp : ∀ᶠ z in l, 0 < u z := by
    filter_upwards [hpos,he] with z h e
    rw [e]; exact rate_pos h.1 h.2.1 h.2.2
  have hs : Tendsto (fun z => b z * u z) l (𝓝 0) :=
    hb.congr' (he.mono fun z h => congrArg (b z * ·) h.symm)
  have hrel := relative_limit (j := fun _ => 2) C hk hp hd hs
  exact hrel.congr' (he.mono fun z h => congrArg (lowValue (A z) 1 / ·) h)

end Pair
end BridgeSpectrum
